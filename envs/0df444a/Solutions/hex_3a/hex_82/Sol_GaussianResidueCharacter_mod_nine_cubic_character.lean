-- Prove2me | solution 1 for GaussianResidueCharacter.mod_nine_cubic_character
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T12:54:25.475097+00:00
-- url     : https://prove2.me/submissions/3ef18def-aec0-4092-8810-5861968efaf2

import Mathlib

namespace GaussianResidueCharacter

open QuadraticAlgebra

private abbrev Gaussian := QuadraticAlgebra ℤ (-1) 0

/-- Coefficientwise reduction of the Gaussian algebra. -/
private def reduce (n : ℕ) : Gaussian →+* QuadraticAlgebra (ZMod n) (-1) 0 where
  toFun z := ⟨(z.re : ZMod n), (z.im : ZMod n)⟩
  map_one' := by ext <;> simp [re_one, im_one]
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by
    ext
    · simp only [re_mul]; push_cast; rfl
    · simp only [im_mul]; push_cast; rfl

private theorem eighth_mod_three (x y : ZMod 3) :
    (⟨x, y⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) ≠ 0 →
      (⟨x, y⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) ^ 8 = 1 := by
  revert x y
  decide +kernel

private theorem coordinates_eighth (z : Gaussian) (hz : reduce 3 z ≠ 0) :
    ∃ A B : ℤ, (z ^ 8).re = 1 + 3 * A ∧ (z ^ 8).im = 3 * B := by
  have h := eighth_mod_three (reduce 3 z).re (reduce 3 z).im (by simpa using hz)
  change (reduce 3 z) ^ 8 = 1 at h
  rw [← map_pow] at h
  have hRe := congrArg QuadraticAlgebra.re h
  have hIm := congrArg QuadraticAlgebra.im h
  change ((z ^ 8).re : ZMod 3) = 1 at hRe
  change ((z ^ 8).im : ZMod 3) = 0 at hIm
  have reDvd : (3 : ℤ) ∣ (z ^ 8).re - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    rw [hRe, sub_self]
  obtain ⟨A, hA⟩ := reDvd
  obtain ⟨B, hB⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hIm
  exact ⟨A, B, by omega, hB⟩

/-- The imaginary coordinate of the principal-unit part of the eighth power, modulo three. -/
private def character (z : Gaussian) : ZMod 3 :=
  ((z ^ 8).im / 3 : ℤ)

/-- On elements nonzero modulo three, the character carries products to sums. -/
private theorem character_mul (z w : Gaussian) (hz : reduce 3 z ≠ 0) (hw : reduce 3 w ≠ 0) :
    character (z * w) = character z + character w := by
  obtain ⟨A, B, hza, hzb⟩ := coordinates_eighth z hz
  obtain ⟨C, D, hwc, hwd⟩ := coordinates_eighth w hw
  have hprod : ((z * w) ^ 8).im = 3 * (B + D + 3 * (A * D + B * C)) := by
    rw [mul_pow, im_mul, hza, hzb, hwc, hwd]
    ring
  unfold character
  rw [hprod, hzb, hwd]
  simp only [Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  push_cast
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]

private theorem character_conjugate (z : Gaussian) (hz : reduce 3 z ≠ 0) :
    character (star z) = -character z := by
  obtain ⟨_, B, _, hB⟩ := coordinates_eighth z hz
  have hstar : ((star z) ^ 8).im = -(z ^ 8).im := by rw [← star_pow, im_star]
  unfold character
  rw [hstar, hB, show -(3 * B) = 3 * -B by ring]
  simp only [Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0), Int.cast_neg]

private theorem character_mul_of_pow_four_eq_one (u z : Gaussian) (hu : u ^ 4 = 1) :
    character (u * z) = character z := by
  have hu8 : u ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, hu, one_pow]
  unfold character
  rw [mul_pow, hu8, one_mul]

private theorem character_intCast (n : ℤ) : character (n : Gaussian) = 0 := by
  unfold character
  rw [← Int.cast_pow, im_intCast]
  norm_num

/-- On the domain of the character, the input residue modulo nine suffices. -/
private theorem character_congr (z w : Gaussian) (hz : reduce 3 z ≠ 0) (hw : reduce 3 w ≠ 0)
    (hzw : reduce 9 z = reduce 9 w) : character z = character w := by
  obtain ⟨_, B, _, hB⟩ := coordinates_eighth z hz
  obtain ⟨_, D, _, hD⟩ := coordinates_eighth w hw
  have he := congrArg (fun t => (t ^ 8).im) hzw
  simp only [← map_pow] at he
  change ((z ^ 8).im : ZMod 9) = ((w ^ 8).im : ZMod 9) at he
  rw [hB, hD] at he
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 9).mp he
  unfold character
  rw [hB, hD]
  simp only [Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mpr ⟨m, by omega⟩

private theorem mod_nine_cubic_character :
    let G := QuadraticAlgebra ℤ (-1) 0
    let nonzero : G → Prop := fun z => (z.re : ZMod 3) ≠ 0 ∨ (z.im : ZMod 3) ≠ 0
    let t : G → ZMod 3 := fun z => ((z ^ 8).im / 3 : ℤ)
    (∀ z w, nonzero z → nonzero w → t (z * w) = t z + t w) ∧
    (∀ z, nonzero z → t (star z) = -t z) ∧
    (∀ u z, u ^ 4 = 1 → t (u * z) = t z) ∧
    (∀ n : ℤ, t (n : G) = 0) ∧
    (∀ z w, nonzero z → nonzero w →
      (z.re : ZMod 9) = (w.re : ZMod 9) → (z.im : ZMod 9) = (w.im : ZMod 9) →
      t z = t w) := by
  dsimp only
  have nonzero_reduce (z : Gaussian)
      (hz : (z.re : ZMod 3) ≠ 0 ∨ (z.im : ZMod 3) ≠ 0) : reduce 3 z ≠ 0 := by
    intro h
    have hr := congrArg QuadraticAlgebra.re h
    have hi := congrArg QuadraticAlgebra.im h
    exact hz.elim (fun hne => hne hr) (fun hne => hne hi)
  refine ⟨?_, ?_, character_mul_of_pow_four_eq_one, character_intCast, ?_⟩
  · intro z w hz hw
    exact character_mul z w (nonzero_reduce z hz) (nonzero_reduce w hw)
  · intro z hz
    exact character_conjugate z (nonzero_reduce z hz)
  · intro z w hz hw hRe hIm
    apply character_congr z w (nonzero_reduce z hz) (nonzero_reduce w hw)
    exact QuadraticAlgebra.ext hRe hIm

end GaussianResidueCharacter

theorem solution :
    let G := QuadraticAlgebra ℤ (-1) 0
    let nonzero : G → Prop := fun z => (z.re : ZMod 3) ≠ 0 ∨ (z.im : ZMod 3) ≠ 0
    let t : G → ZMod 3 := fun z => ((z ^ 8).im / 3 : ℤ)
    (∀ z w, nonzero z → nonzero w → t (z * w) = t z + t w) ∧
    (∀ z, nonzero z → t (star z) = -t z) ∧
    (∀ u z, u ^ 4 = 1 → t (u * z) = t z) ∧
    (∀ n : ℤ, t (n : G) = 0) ∧
    (∀ z w, nonzero z → nonzero w →
      (z.re : ZMod 9) = (w.re : ZMod 9) → (z.im : ZMod 9) = (w.im : ZMod 9) →
      t z = t w) :=
  GaussianResidueCharacter.mod_nine_cubic_character
