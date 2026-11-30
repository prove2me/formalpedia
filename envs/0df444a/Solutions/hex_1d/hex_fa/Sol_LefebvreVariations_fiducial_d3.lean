-- Prove2me | solution 1 for LefebvreVariations.fiducial_d3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:45:12.663849+00:00
-- url     : https://prove2.me/submissions/c6b19338-4108-4473-bd72-881a2469b2f6

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.InnerProductSpace.PiL2

open Complex

lemma sic3_w0 : ZMod.stdAddChar (0 : ZMod 3) = 1 := AddChar.map_zero_eq_one _

lemma sic3_exp (k : ℕ) : ZMod.stdAddChar ((k : ℤ) : ZMod 3) =
    ⟨Real.cos (2 * Real.pi * k / 3), Real.sin (2 * Real.pi * k / 3)⟩ := by
  rw [ZMod.stdAddChar_coe]
  have : 2 * (Real.pi : ℂ) * I * ((k : ℤ) : ℂ) / ((3 : ℕ) : ℂ)
      = ((2 * Real.pi * k / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [this]
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re _
  · exact Complex.exp_ofReal_mul_I_im _

lemma sic3_w1 : ZMod.stdAddChar (1 : ZMod 3) = ⟨-1/2, √3/2⟩ := by
  have h := sic3_exp 1
  simp only [Nat.cast_one, Int.cast_one, mul_one] at h
  rw [h, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  norm_num

lemma sic3_w2 : ZMod.stdAddChar (2 : ZMod 3) = ⟨-1/2, -(√3/2)⟩ := by
  have h := sic3_exp 2
  simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
  rw [h, show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  norm_num

lemma sic3_sum (f : ZMod 3 → ℂ) : ∑ x, f x = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sic3_sumR (f : ZMod 3 → ℝ) : ∑ x, f x = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The fiducial `(0, 1, -1)/√2`. -/
noncomputable def sic3ψ : ZMod 3 → ℂ := ![0, (((√2)⁻¹ : ℝ) : ℂ), ((-(√2)⁻¹ : ℝ) : ℂ)]

lemma sic3ψ0 : sic3ψ 0 = 0 := rfl
lemma sic3ψ1 : sic3ψ 1 = (((√2)⁻¹ : ℝ) : ℂ) := rfl
lemma sic3ψ2 : sic3ψ 2 = ((-(√2)⁻¹ : ℝ) : ℂ) := rfl

lemma sic3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide

lemma sic3_arith : (2 : ZMod 3) * 2 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) + 2 = 0 ∧
    (2 : ZMod 3) + 1 = 0 ∧ (2 : ZMod 3) + 2 = 1 := by decide

theorem solution :
    ∃ ψ : ZMod 3 → ℂ,
      (∑ x : ZMod 3, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod 3, (a,b) ≠ (0,0) →
        Complex.normSq (∑ x : ZMod 3, star (ψ x) *
          (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((3 : ℕ) : ℝ) + 1)⁻¹ := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s4 : √2 ^ 4 = 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, s2]; norm_num
  obtain ⟨a22, a11, a12, a21, a22'⟩ := sic3_arith
  refine ⟨sic3ψ, ?_, ?_⟩
  · rw [sic3_sumR, sic3ψ0, sic3ψ1, sic3ψ2, Complex.normSq_ofReal, Complex.normSq_ofReal]
    simp only [map_zero]; nlinarith
  · intro a b hab
    rw [sic3_sum]
    rcases sic3_cases a with rfl | rfl | rfl <;> rcases sic3_cases b with rfl | rfl | rfl
    · exact absurd rfl hab
    all_goals simp only [zero_mul, one_mul, mul_one,
      add_zero, zero_add, a22, a11, a12, a21, a22', sic3ψ0, sic3ψ1, sic3ψ2, sic3_w0, sic3_w1,
      sic3_w2, star_zero, zero_mul, mul_zero, Complex.star_def, Complex.conj_ofReal]
    all_goals simp [Complex.normSq_apply]
    all_goals ring_nf
    all_goals simp only [s4, s3]
    all_goals norm_num
