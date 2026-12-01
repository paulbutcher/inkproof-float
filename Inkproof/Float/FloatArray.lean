/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Float.FloatModel

/-! Equality and printing of `FloatArray`, by the bits of its elements. -/

namespace Inkproof.Float

theorem Float.toBits_injective {x y : Float} (h : x.toBits = y.toBits) : x = y :=
  Internal.FloatModel.toBits_injective h

theorem Float.toBits_eq_iff {x y : Float} : x.toBits = y.toBits ↔ x = y :=
  ⟨Float.toBits_injective, congrArg Float.toBits⟩

/-- Two arrays are equal when their sizes agree and every element has equal bits, so NaN equals
itself and `0.0` differs from `-0.0`. -/
theorem FloatArray.eq_iff_bits {a b : FloatArray} :
    a = b ↔ a.size = b.size ∧
      ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), (a.get i ha).toBits = (b.get i hb).toBits := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ _ => rfl⟩
  · rintro ⟨hs, h⟩
    apply FloatArray.ext
    apply Array.ext hs
    intro i ha hb
    exact Float.toBits_injective (h i ha hb)

instance : DecidableEq FloatArray := fun a b =>
  decidable_of_iff (a.size = b.size ∧ ∀ i : Fin a.size, ∀ hb : i.1 < b.size,
      (a.get i.1 i.2).toBits = (b.get i.1 hb).toBits)
    (by
      rw [FloatArray.eq_iff_bits]
      exact and_congr_right fun hs => ⟨fun h i ha hb => h ⟨i, ha⟩ hb, fun h i hb => h i.1 i.2 hb⟩)

instance : Repr FloatArray where
  reprPrec a p := Repr.addAppParen ("FloatArray.mk " ++ repr a.data) p

theorem FloatArray.repr_eq (a : FloatArray) (p : Nat) :
    reprPrec a p = Repr.addAppParen ("FloatArray.mk " ++ repr a.data) p :=
  rfl

end Inkproof.Float
