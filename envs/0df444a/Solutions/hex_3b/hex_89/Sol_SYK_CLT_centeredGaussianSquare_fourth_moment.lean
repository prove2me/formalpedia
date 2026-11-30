-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquare_fourth_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:14.985741+00:00
-- url     : https://prove2.me/submissions/2e05c679-c6f8-4d55-ba5d-1d059aadebac

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
public import Theorems.hex_a9.hex_13.Thm_SYK_GaussianChaos_hermite_two_eval
public import Theorems.hex_9b.hex_cb.Thm_SYK_GaussianChaos_integrable_hermiteMulti_mul
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local fun_prop] SYK.CLT.centeredGaussianSquare_measurable
attribute [local fun_prop] SYK.CLT.normalizedQuadraticSum_measurable
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK.CLT
private theorem hermite_four_eval (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite 4) = x ^ 4 - 6 * x ^ 2 + 3 := by
  norm_num [Polynomial.hermite_succ, Polynomial.hermite_one]
  rw [map_ofNat]
  ring
private theorem integrable_hermite_pair_real (n m : ℕ) :
    Integrable (fun x : ℝ =>
      Polynomial.aeval x (Polynomial.hermite n) *
        Polynomial.aeval x (Polynomial.hermite m))
      (gaussianReal 0 1) := by
  have h := integrable_hermiteMulti_mul (ι := Unit)
    (fun _ => n) (fun _ => m)
  have hp := measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()
  apply (hp.integrable_comp (by fun_prop)).mp
  simpa [hermiteMulti, gaussianCouplings, Function.comp_def] using h
private theorem centeredGaussianSquare_pow_four_pointwise (x : ℝ) :
    centeredGaussianSquare x ^ 4 =
      ((Polynomial.aeval x (Polynomial.hermite 4)) ^ 2 +
        8 * Polynomial.aeval x (Polynomial.hermite 4) *
          Polynomial.aeval x (Polynomial.hermite 2) +
        4 * Polynomial.aeval x (Polynomial.hermite 4) +
        16 * (Polynomial.aeval x (Polynomial.hermite 2)) ^ 2 +
        16 * Polynomial.aeval x (Polynomial.hermite 2) + 4) / 4 := by
  rw [hermite_four_eval, hermite_two_eval]
  unfold centeredGaussianSquare
  rw [div_pow]
  have hsqrt : Real.sqrt 2 ^ 4 = (4 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt]
  ring
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution :
    (∫ x, centeredGaussianSquare x ^ 4 ∂gaussianReal 0 1) = 15 := by
  let H₂ : ℝ → ℝ := fun x => Polynomial.aeval x (Polynomial.hermite 2)
  let H₄ : ℝ → ℝ := fun x => Polynomial.aeval x (Polynomial.hermite 4)
  have h44 : Integrable (fun x => H₄ x ^ 2) (gaussianReal 0 1) := by
    simpa only [H₄, pow_two] using integrable_hermite_pair_real 4 4
  have h42 : Integrable (fun x => H₄ x * H₂ x) (gaussianReal 0 1) := by
    exact integrable_hermite_pair_real 4 2
  have h22 : Integrable (fun x => H₂ x ^ 2) (gaussianReal 0 1) := by
    simpa only [H₂, pow_two] using integrable_hermite_pair_real 2 2
  have h4 : Integrable H₄ (gaussianReal 0 1) := by
    simpa [H₄, Polynomial.hermite_zero] using integrable_hermite_pair_real 4 0
  have h2 : Integrable H₂ (gaussianReal 0 1) := by
    simpa [H₂, Polynomial.hermite_zero] using integrable_hermite_pair_real 2 0
  have e44 : (∫ x, H₄ x ^ 2 ∂gaussianReal 0 1) = 24 := by
    have h := hermite_pair_integral_real 4 4
    simpa only [H₄, pow_two, if_pos rfl, if_true,
      show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] using h
  have e42 : (∫ x, H₄ x * H₂ x ∂gaussianReal 0 1) = 0 := by
    simpa [H₄, H₂] using hermite_pair_integral_real 4 2
  have e22 : (∫ x, H₂ x ^ 2 ∂gaussianReal 0 1) = 2 := by
    simpa [H₂, pow_two] using hermite_pair_integral_real 2 2
  have e4 : (∫ x, H₄ x ∂gaussianReal 0 1) = 0 := by
    simpa [H₄, Polynomial.hermite_zero] using hermite_pair_integral_real 4 0
  have e2 : (∫ x, H₂ x ∂gaussianReal 0 1) = 0 := by
    simpa [H₂, Polynomial.hermite_zero] using hermite_pair_integral_real 2 0
  -- Integrate the six terms of the Hermite expansion once; orthogonality kills the mixed terms.
  let terms : Fin 6 → ℝ → ℝ :=
    ![fun x => H₄ x ^ 2, fun x => 8 * (H₄ x * H₂ x), fun x => 4 * H₄ x,
      fun x => 16 * H₂ x ^ 2, fun x => 16 * H₂ x, fun _ => 4]
  have hterms : ∀ i, Integrable (terms i) (gaussianReal 0 1) := by
    intro i
    fin_cases i
    · exact h44
    · exact h42.const_mul 8
    · exact h4.const_mul 4
    · exact h22.const_mul 16
    · exact h2.const_mul 16
    · exact integrable_const 4
  have hexpansion (x : ℝ) : centeredGaussianSquare x ^ 4 = (∑ i, terms i x) / 4 := by
    rw [centeredGaussianSquare_pow_four_pointwise]
    change (H₄ x ^ 2 + 8 * H₄ x * H₂ x + 4 * H₄ x +
      16 * H₂ x ^ 2 + 16 * H₂ x + 4) / 4 = _
    simp [terms, Fin.sum_univ_succ, mul_assoc, add_assoc]
  calc
    (∫ x, centeredGaussianSquare x ^ 4 ∂gaussianReal 0 1) =
        (∫ x, ∑ i, terms i x ∂gaussianReal 0 1) / 4 := by
      simp_rw [hexpansion]
      rw [integral_div]
    _ = (∑ i, ∫ x, terms i x ∂gaussianReal 0 1) / 4 := by
      rw [integral_finsetSum Finset.univ (fun i _ => hterms i)]
    _ = 15 := by
      norm_num [terms, Fin.sum_univ_succ, integral_const_mul, e44, e42, e4, e22, e2]
end SYK.CLT
