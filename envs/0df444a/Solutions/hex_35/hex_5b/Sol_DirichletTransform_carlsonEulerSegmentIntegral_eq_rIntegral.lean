-- Prove2me | solution 1 for DirichletTransform.carlsonEulerSegmentIntegral_eq_rIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:25:58.466136+00:00
-- url     : https://prove2.me/submissions/c9cc2ffe-1b7d-404a-a0e7-bbaf06469b6d

module
public import Definitions.hex_88.hex_86.Def_Carlson_R_SingleIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_92.hex_68.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {a a' : ℂ} {b p q : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i)
    (hb : b ∈ mvBetaConvergent)
    (hp : ∀ i, p i ≠ 0)
    (hsegment : ∀ i, ∀ u : ℝ, u ∈ Set.Icc 0 1 →
      (1 - u : ℂ) * p i + (u : ℂ) * q i ≠ 0)
    (hlog : CompatibleCarlsonSegmentLogs p q)
    (hratio : carlsonEndpointRatio p q ∈ carlsonRVariableDomain) :
    carlsonEulerSegmentIntegral a a' b p q =
      betaIntegral a a' * (∏ i, (p i) ^ (-b i)) *
        carlsonRIntegral (-a) b (carlsonEndpointRatio p q) := by
  let P : ℂ := ∏ i, (p i) ^ (-b i)
  have hpoint (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) *
          ∏ i, ((1 - u : ℂ) * p i + (u : ℂ) * q i) ^ (-b i) =
        P * ((u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) *
          ∏ i, ((1 - u : ℂ) + (u : ℂ) * carlsonEndpointRatio p q i) ^ (-b i)) := by
    have hfactor (i : ι) :
        (1 - u : ℂ) * p i + (u : ℂ) * q i =
          p i * ((1 - u : ℂ) + (u : ℂ) * (q i / p i)) := by
      field_simp [hp i]
    have hpow (i : ι) :
        ((1 - u : ℂ) * p i + (u : ℂ) * q i) ^ (-b i) =
          (p i) ^ (-b i) *
            ((1 - u : ℂ) + (u : ℂ) * carlsonEndpointRatio p q i) ^ (-b i) := by
      change ((1 - u : ℂ) * p i + (u : ℂ) * q i) ^ (-b i) =
        (p i) ^ (-b i) * ((1 - u : ℂ) + (u : ℂ) * (q i / p i)) ^ (-b i)
      have haff : (1 - u : ℂ) * p i + (u : ℂ) * q i ≠ 0 :=
        hsegment i u ⟨hu.1.le, hu.2.le⟩
      have hnorm : (1 - u : ℂ) + (u : ℂ) * (q i / p i) ≠ 0 := by
        intro hz
        apply haff
        rw [hfactor i, hz, mul_zero]
      rw [cpow_def_of_ne_zero haff, cpow_def_of_ne_zero (hp i),
        cpow_def_of_ne_zero hnorm, hlog i u hu, add_mul, exp_add]
    have hprod :
        (∏ i, ((1 - u : ℂ) * p i + (u : ℂ) * q i) ^ (-b i)) =
          P * ∏ i,
            ((1 - u : ℂ) + (u : ℂ) * carlsonEndpointRatio p q i) ^ (-b i) := by
      calc
        _ = ∏ i, (p i) ^ (-b i) *
            ((1 - u : ℂ) + (u : ℂ) * carlsonEndpointRatio p q i) ^ (-b i) := by
              apply Finset.prod_congr rfl
              intro i _
              exact hpow i
        _ = _ := by rw [Finset.prod_mul_distrib]
    rw [hprod]
    ring
  unfold carlsonEulerSegmentIntegral
  calc
    (∫ u : ℝ in Set.Ioo 0 1,
        (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) *
          ∏ i, ((1 - u : ℂ) * p i + (u : ℂ) * q i) ^ (-b i)) =
      P * carlsonRUnitIntervalIntegral a a' b (carlsonEndpointRatio p q) := by
        rw [carlsonRUnitIntervalIntegral, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        exact hpoint u hu
    _ = betaIntegral a a' * (∏ i, (p i) ^ (-b i)) *
        carlsonRIntegral (-a) b (carlsonEndpointRatio p q) := by
      rw [carlsonRUnitIntervalIntegral_eq ha ha' hsum hb hratio]
      dsimp only [P]
      ring
end DirichletTransform
