/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Float.FloatModel
import Inkproof.Float.FloatOrder
import Inkproof.Float.Exact

namespace Inkproof.Float

namespace Internal.ToNat

open Float.Model Float.Model.UnpackedFloat

theorem repeat_shiftRightOne (n : Nat) (em : ExtendedMantissa) :
    (n.repeat ExtendedMantissa.shiftRightOne em).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih =>
    show ((n.repeat ExtendedMantissa.shiftRightOne em).mantissa) / 2 = _
    rw [ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    roundToInt s m e = s.apply (if 0 ≤ e then ((m * 2 ^ e.toNat : Nat) : Int) else ((m / 2 ^ (-e).toNat : Nat) : Int)) := by
  unfold roundToInt decreaseExponent shiftToExponent
  simp only [ExtendedMantissa.ofMantissaAndAccuracy, HShiftRight.hShiftRight, Nat.shiftLeft_eq]
  rw [repeat_shiftRightOne]
  by_cases h : 0 ≤ e
  · have h1 : (e - 0).toNat = e.toNat := by omega
    have h2 : (0 - (e - ((e - 0).toNat : Int))).toNat = 0 := by omega
    rw [h2, h1]
    simp [h]
  · have h1 : (e - 0).toNat = 0 := by omega
    have h2 : (0 - (e - ((e - 0).toNat : Int))).toNat = (-e).toNat := by omega
    rw [h2, h1]
    simp [h]

theorem floor_scaleTwoPow (m : Nat) (e : Int) :
    (scaleTwoPow m e).floor =
      if 0 ≤ e then ((m * 2 ^ e.toNat : Nat) : Int) else ((m / 2 ^ (-e).toNat : Nat) : Int) := by
  by_cases h : 0 ≤ e
  · simp only [h, ↓reduceIte]
    rw [scaleTwoPow_of_nonneg m h]
    have := Rat.floor_intCast ((m * 2 ^ e.toNat : Nat) : Int)
    rw [← this]
    congr 1
    push_cast
    rfl
  · simp only [h, ↓reduceIte]
    rw [scaleTwoPow_of_neg m (by omega)]
    have hN : (0 : Nat) < 2 ^ (-e).toNat := Nat.two_pow_pos _
    have hNr : (0 : Rat) < ((2 ^ (-e).toNat : Nat) : Rat) := by exact_mod_cast hN
    have h1 : (m / 2 ^ (-e).toNat) * 2 ^ (-e).toNat ≤ m := Nat.div_mul_le_self _ _
    have h2 : m < 2 ^ (-e).toNat * (m / 2 ^ (-e).toNat + 1) := Nat.lt_mul_div_succ _ hN
    have r1 : (((m / 2 ^ (-e).toNat : Nat) : Int) : Rat) * ((2 ^ (-e).toNat : Nat) : Rat) ≤ (m : Rat) := by
      exact_mod_cast h1
    have r2 : (m : Rat) < ((((m / 2 ^ (-e).toNat : Nat) : Int) + 1 : Int) : Rat) * ((2 ^ (-e).toNat : Nat) : Rat) := by
      have : (m : Rat) < (((m / 2 ^ (-e).toNat : Nat) : Nat) + 1 : Nat) * ((2 ^ (-e).toNat : Nat) : Rat) := by
        exact_mod_cast (by rw [Nat.mul_comm]; exact h2)
      exact_mod_cast this
    have a1 := Rat.le_floor_iff.mpr (Rat.not_lt.mp fun hc => absurd ((Rat.div_lt_iff hNr).mp hc) (Rat.not_lt.mpr r1))
    have a2 := Rat.floor_lt_iff.mpr ((Rat.div_lt_iff hNr).mpr r2)
    omega

theorem scaleTwoPow_nonneg (m : Nat) (e : Int) : 0 ≤ scaleTwoPow m e := by
  by_cases h : 0 ≤ e
  · rw [scaleTwoPow_of_nonneg m h]
    exact_mod_cast Nat.zero_le _
  · rw [scaleTwoPow_of_neg m (by omega)]
    have hNr : (0 : Rat) < ((2 ^ (-e).toNat : Nat) : Rat) := by exact_mod_cast Nat.two_pow_pos _
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (Rat.inv_pos.mpr hNr))

/-- Truncation toward zero. -/
def trunc (q : Rat) : Int := if 0 ≤ q then q.floor else q.ceil

theorem toInt_of_value (lo hi : Int) (u : UnpackedFloat) {q : Rat} (h : unpackedValue u = some q) :
    u.toInt lo hi = trunc q := by
  cases u with
  | notANumber => simp [unpackedValue] at h
  | infinity _ => simp [unpackedValue] at h
  | zero s =>
    simp only [unpackedValue, Option.some.injEq] at h
    subst h
    have h0 : (0 : Rat).floor = 0 := by simpa using Rat.floor_intCast 0
    simp [UnpackedFloat.toInt, trunc, h0]
  | finite s m e hm =>
    simp only [unpackedValue, Option.some.injEq] at h
    subst h
    have hn := scaleTwoPow_nonneg m e
    have hf := floor_scaleTwoPow m e
    have h0 : (0 : Rat).floor = 0 := by simpa using Rat.floor_intCast 0
    cases s
    · simp only [UnpackedFloat.toInt, roundToInt_eq, Sign.apply, trunc]
      rw [← hf]
      by_cases hz : 0 ≤ -scaleTwoPow m e
      · have s0 : scaleTwoPow m e = 0 := Rat.le_antisymm (by grind) hn
        simp [s0, h0]
      · simp only [hz, ↓reduceIte, Rat.ceil_eq_neg_floor_neg, Rat.neg_neg]
    · simp only [UnpackedFloat.toInt, roundToInt_eq, Sign.apply, trunc]
      rw [← hf]
      simp only [hn, ↓reduceIte]

theorem toNat_unpacked (u : UnpackedFloat) :
    u.toUInt64.toNat = min (u.toInt 0 (2 ^ 64 - 1)).toNat (2 ^ 64 - 1) := by
  show (BitVec.ofNatClamp 64 _).toNat = _
  rw [BitVec.toNat_ofNatClamp]
  rfl

theorem toInt_unpacked (u : UnpackedFloat) :
    u.toInt64.toInt = max (-2 ^ 63) (min (2 ^ 63 - 1) (u.toInt (-2 ^ 63) (2 ^ 63 - 1))) := by
  have hmin : Int64.minValue.toInt = -2 ^ 63 := by decide
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  show (Int64.ofIntClamp _).toInt = _
  unfold Int64.ofIntClamp Int64.ofIntLE
  rw [hmin, hmax]
  have hs : Int64.size = 2 ^ 64 := rfl
  split
  · rename_i hl
    split
    · rename_i hr
      rw [Int64.toInt_ofInt, hs, Int.bmod_eq_of_le] <;> omega
    · omega
  · omega

open Internal.FloatModel in
theorem float_cases (x : Float) :
    x.toModel.unpack = .notANumber ∨
    (∃ q, unpackedValue x.toModel.unpack = some q ∧ x.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52) ∨
    (x.toModel.unpack = .infinity .positive ∧ x.toBits.toNat = 2047 * 2 ^ 52) ∨
    (x.toModel.unpack = .infinity .negative ∧ x.toBits.toNat = 2 ^ 63 + 2047 * 2 ^ 52) := by
  have hb : x.toBits.toNat < 2 ^ 64 := x.toBits.toNat_lt
  show _ ∨ _ ∨ _ ∨ _
  refine unpack_cases x.toBits.toBitVec
    (fun u => u = .notANumber ∨
      (∃ q, unpackedValue u = some q ∧ x.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52) ∨
      (u = .infinity .positive ∧ x.toBits.toNat = 2047 * 2 ^ 52) ∨
      (u = .infinity .negative ∧ x.toBits.toNat = 2 ^ 63 + 2047 * 2 ^ 52))
    ?_ ?_ ?_ ?_ ?_
  all_goals simp only [UInt64.toNat_toBitVec, sgn, unpackedValue] at *
  · intros; exact Or.inl trivial
  · intro h1 h2
    by_cases hs : x.toBits.toNat < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      right; right; left; exact ⟨trivial, by omega⟩
    · simp only [hs, ↓reduceIte]
      right; right; right; exact ⟨trivial, by omega⟩
  · intro h1 h2
    right; left; exact ⟨_, rfl, by omega⟩
  · intro h1 h2
    right; left; exact ⟨_, rfl, by omega⟩
  · intro h1 h2 h3
    right; left; exact ⟨_, rfl, by omega⟩

theorem unpacked_toInt_of_nan (lo hi : Int) {u : UnpackedFloat} (h : u = .notANumber) : u.toInt lo hi = 0 := by
  subst h; rfl

theorem unpacked_toInt_of_posInf (lo hi : Int) : (UnpackedFloat.infinity .positive).toInt lo hi = hi := rfl

theorem unpacked_toInt_of_negInf (lo hi : Int) : (UnpackedFloat.infinity .negative).toInt lo hi = lo := rfl

theorem trunc_mono {q r : Rat} (h : q ≤ r) : trunc q ≤ trunc r := by
  unfold trunc
  by_cases hq : 0 ≤ q
  · have hr : 0 ≤ r := Rat.le_trans hq h
    simp only [hq, hr, ↓reduceIte]
    exact Rat.floor_monotone h
  · by_cases hr : 0 ≤ r
    · have h1 : 0 ≤ r.floor := Rat.le_floor_iff.mpr (by simpa using hr)
      have h2 : q.ceil ≤ 0 := Rat.ceil_le_iff.mpr (by simpa using Rat.le_of_lt (Rat.not_le.mp hq))
      simp only [hq, hr, ↓reduceIte]
      omega
    · simp only [hq, hr, ↓reduceIte]
      rw [Rat.ceil_eq_neg_floor_neg, Rat.ceil_eq_neg_floor_neg]
      have := Rat.floor_monotone (show -r ≤ -q by grind)
      omega

/-- The clamp of `v` to `[lo, hi]`. -/
def clampInt (lo hi v : Int) : Int := max lo (min hi v)

theorem clamp_cases (x : Float) (lo hi : Int) :
    (x.isNaN = true ∧ x.toModel.unpack.toInt lo hi = 0) ∨
    (∃ q, Float.toRat x = some q ∧ x.toModel.unpack.toInt lo hi = trunc q ∧
      x.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52) ∨
    (x.toBits.toNat = 2047 * 2 ^ 52 ∧ x.toModel.unpack.toInt lo hi = hi) ∨
    (x.toBits.toNat = 2 ^ 63 + 2047 * 2 ^ 52 ∧ x.toModel.unpack.toInt lo hi = lo) := by
  rcases float_cases x with h | ⟨q, hq, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
  · left
    exact ⟨by simp [Float.isNaN, Float.Model.isNaN, h, UnpackedFloat.isNaN], unpacked_toInt_of_nan _ _ h⟩
  · right; left
    exact ⟨q, by rw [Float.toRat_eq_value]; exact hq, toInt_of_value _ _ _ hq, hn⟩
  · right; right; left
    exact ⟨hn, by rw [h]; rfl⟩
  · right; right; right
    exact ⟨hn, by rw [h]; rfl⟩

theorem not_nan_of_le {x y : Float} (h : x ≤ y) : x.isNaN = false ∧ y.isNaN = false := by
  have h' : x.toModel.unpack.le y.toModel.unpack = true := h
  unfold UnpackedFloat.le at h'
  simp only [Float.isNaN, Float.Model.isNaN]
  cases hx : x.toModel.unpack <;> cases hy : y.toModel.unpack <;>
    simp_all [UnpackedFloat.compare, UnpackedFloat.isNaN]

open Internal.FloatModel in
theorem clamp_mono (lo hi : Int) (hl : lo ≤ hi) {x y : Float} (h : x ≤ y) :
    clampInt lo hi (x.toModel.unpack.toInt lo hi) ≤ clampInt lo hi (y.toModel.unpack.toInt lo hi) := by
  obtain ⟨hx, hy⟩ := not_nan_of_le h
  have hk := (le_iff_key hx hy).mp h
  have hxb := x.toBits.toNat_lt
  have hyb := y.toBits.toNat_lt
  simp only [K] at hk
  unfold clampInt
  rcases clamp_cases x lo hi with ⟨h1, _⟩ | ⟨qx, hqx, ex, bx⟩ | ⟨bx, ex⟩ | ⟨bx, ex⟩ <;>
  rcases clamp_cases y lo hi with ⟨h2, _⟩ | ⟨qy, hqy, ey, by_⟩ | ⟨by_, ey⟩ | ⟨by_, ey⟩ <;>
  first
  | (simp_all; done)
  | (rw [ex, ey]; omega)
  | (split at hk <;> split at hk <;> omega)
  | (rw [ex]; omega)
  | (rw [ey]; omega)
  | skip
  all_goals
    have := trunc_mono (Float.toRat_mono hqx hqy h)
    rw [ex, ey]
    omega

theorem unpack_of_isNaN {x : Float} (h : x.isNaN = true) : x.toModel.unpack = .notANumber := by
  cases hx : x.toModel.unpack <;> simp_all [Float.isNaN, Float.Model.isNaN, UnpackedFloat.isNaN]

theorem unpack_of_isInf {x : Float} (h : x.isInf = true) :
    x.toModel.unpack = .infinity .positive ∨ x.toModel.unpack = .infinity .negative := by
  cases hx : x.toModel.unpack <;>
    simp_all [Float.isInf, Float.Model.isInf, UnpackedFloat.isInf]
  rename_i s
  cases s <;> simp

open Internal.FloatModel in
theorem posInf_iff {x : Float} (hi : x.isInf = true) : 0 ≤ x ↔ x.toModel.unpack = .infinity .positive := by
  have hn : x.isNaN = false := by
    rcases unpack_of_isInf hi with h | h <;> simp [Float.isNaN, Float.Model.isNaN, h, UnpackedFloat.isNaN]
  have h0 : (0 : Float).isNaN = false := by decide
  have hk := le_iff_key (x := 0) (y := x) h0 hn
  have hb : (0 : Float).toBits.toNat = 0 := by decide
  have hxb := x.toBits.toNat_lt
  rw [hk, hb]
  simp only [K]
  rcases float_cases x with h | ⟨q, hq, _⟩ | ⟨h, hn'⟩ | ⟨h, hn'⟩
  · rcases unpack_of_isInf hi with h' | h' <;> simp_all
  · rcases unpack_of_isInf hi with h' | h' <;> simp_all [unpackedValue]
  · simp [h, hn']
  · simp [h, hn']

end Internal.ToNat

end Inkproof.Float
