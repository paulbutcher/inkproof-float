/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Float.Internal.ToNat

namespace Inkproof.Float

open Float.Model Float.Model.UnpackedFloat Internal.ToNat

/-- Truncation toward zero, saturating at the bounds of `UInt64`: the natural number `x` converts
to, with NaN and negatives giving `0` and `+∞` giving `2 ^ 64 - 1`. -/
def Float.toNat (x : Float) : Nat := x.toUInt64.toNat

/-- Truncation toward zero, saturating at the bounds of `Int64`: NaN gives `0`, `+∞` gives
`2 ^ 63 - 1` and `-∞` gives `-2 ^ 63`. -/
def Float.toInt (x : Float) : Int := x.toInt64.toInt

private theorem toNat_cast (x : Float) :
    (Float.toNat x : Int) = clampInt 0 (2 ^ 64 - 1) (x.toModel.unpack.toInt 0 (2 ^ 64 - 1)) := by
  show ((x.toModel.unpack.toUInt64.toNat : Nat) : Int) = _
  rw [toNat_unpacked]
  unfold clampInt
  omega

private theorem toInt_clamp (x : Float) :
    Float.toInt x = clampInt (-2 ^ 63) (2 ^ 63 - 1) (x.toModel.unpack.toInt (-2 ^ 63) (2 ^ 63 - 1)) :=
  toInt_unpacked _

theorem Float.toNat_mono {x y : Float} (h : x ≤ y) : Float.toNat x ≤ Float.toNat y := by
  have := clamp_mono 0 (2 ^ 64 - 1) (by omega) h
  rw [← toNat_cast, ← toNat_cast] at this
  omega

theorem Float.toInt_mono {x y : Float} (h : x ≤ y) : Float.toInt x ≤ Float.toInt y := by
  have := clamp_mono (-2 ^ 63) (2 ^ 63 - 1) (by omega) h
  rw [← toInt_clamp, ← toInt_clamp] at this
  exact this

/-- The value is `⌊q⌋` clamped to the range of `UInt64`, where `q` is the exact value of `x`; there is
no theorem about `Float.floor x`, which Lean leaves opaque. -/
theorem Float.toNat_of_toRat {x : Float} {q : Rat} (h : Float.toRat x = some q) :
    Float.toNat x = min q.floor.toNat (2 ^ 64 - 1) := by
  rw [Float.toRat_eq_value] at h
  show x.toModel.unpack.toUInt64.toNat = _
  rw [toNat_unpacked, toInt_of_value _ _ _ h]
  congr 1
  unfold trunc
  by_cases hq : 0 ≤ q
  · simp [hq]
  · have h1 : q.floor < 0 := Rat.floor_lt_iff.mpr (by simpa using Rat.not_le.mp hq)
    have h2 : q.ceil ≤ 0 := Rat.ceil_le_iff.mpr (by simpa using Rat.le_of_lt (Rat.not_le.mp hq))
    simp only [hq, ↓reduceIte]
    omega

theorem Float.toInt_of_toRat {x : Float} {q : Rat} (h : Float.toRat x = some q) :
    Float.toInt x = max (-2 ^ 63) (min (2 ^ 63 - 1) (if 0 ≤ q then q.floor else q.ceil)) := by
  rw [Float.toRat_eq_value] at h
  rw [toInt_clamp, toInt_of_value _ _ _ h]
  rfl

theorem Float.toNat_of_isNaN {x : Float} (h : x.isNaN = true) : Float.toNat x = 0 := by
  have := toNat_cast x
  rw [unpacked_toInt_of_nan _ _ (unpack_of_isNaN h)] at this
  unfold clampInt at this
  omega

theorem Float.toInt_of_isNaN {x : Float} (h : x.isNaN = true) : Float.toInt x = 0 := by
  rw [toInt_clamp, unpacked_toInt_of_nan _ _ (unpack_of_isNaN h)]
  unfold clampInt
  omega

/-- `x` is `+∞`, given as `0 ≤ x` for an infinity. -/
theorem Float.toNat_of_posInf {x : Float} (hi : x.isInf = true) (h : 0 ≤ x) :
    Float.toNat x = 2 ^ 64 - 1 := by
  have := toNat_cast x
  rw [(posInf_iff hi).mp h, unpacked_toInt_of_posInf] at this
  unfold clampInt at this
  omega

/-- `x` is `-∞`, given as `¬ 0 ≤ x` for an infinity. -/
theorem Float.toNat_of_negInf {x : Float} (hi : x.isInf = true) (h : ¬ 0 ≤ x) : Float.toNat x = 0 := by
  have hn : x.toModel.unpack = .infinity .negative := by
    rcases unpack_of_isInf hi with h' | h'
    · exact absurd ((posInf_iff hi).mpr h') h
    · exact h'
  have := toNat_cast x
  rw [hn, unpacked_toInt_of_negInf] at this
  unfold clampInt at this
  omega

theorem Float.toInt_of_posInf {x : Float} (hi : x.isInf = true) (h : 0 ≤ x) :
    Float.toInt x = 2 ^ 63 - 1 := by
  rw [toInt_clamp, (posInf_iff hi).mp h, unpacked_toInt_of_posInf]
  unfold clampInt
  omega

theorem Float.toInt_of_negInf {x : Float} (hi : x.isInf = true) (h : ¬ 0 ≤ x) :
    Float.toInt x = -2 ^ 63 := by
  have hn : x.toModel.unpack = .infinity .negative := by
    rcases unpack_of_isInf hi with h' | h'
    · exact absurd ((posInf_iff hi).mpr h') h
    · exact h'
  rw [toInt_clamp, hn, unpacked_toInt_of_negInf]
  unfold clampInt
  omega

/-- A float holding the natural number `n` below `2 ^ 64` converts to `n`. -/
theorem Float.toNat_of_toRat_natCast {x : Float} {n : Nat} (h : Float.toRat x = some (n : Rat))
    (hn : n < 2 ^ 64) : Float.toNat x = n := by
  rw [Float.toNat_of_toRat h]
  have : ((n : Int) : Rat).floor = n := Rat.floor_intCast n
  simp only [Rat.intCast_natCast] at this
  rw [this]
  omega

/-- A float holding the integer `z` in the range of `Int64` converts to `z`. -/
theorem Float.toInt_of_toRat_intCast {x : Float} {z : Int} (h : Float.toRat x = some (z : Rat))
    (hl : -2 ^ 63 ≤ z) (hh : z ≤ 2 ^ 63 - 1) : Float.toInt x = z := by
  rw [Float.toInt_of_toRat h]
  by_cases hz : 0 ≤ (z : Rat)
  · have : (z : Rat).floor = z := Rat.floor_intCast z
    simp only [hz, ↓reduceIte, this]
    omega
  · have : (z : Rat).ceil = z := Rat.ceil_intCast z
    simp only [hz, ↓reduceIte, this]
    omega

end Inkproof.Float
