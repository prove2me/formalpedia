-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonRSlit_pair_inversion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:45:54.991964+00:00
-- url     : https://prove2.me/submissions/48533ae7-b817-4eef-a3c5-b10750b3e7bc

module
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_f9.hex_56.Def_Carlson_TwoVariable_R_Inversion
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
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_b3.hex_aa.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_normalize_first
public import Theorems.hex_8f.hex_b6.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_pair_swap
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_ff.hex_e6.Thm_DirichletTransform_regCarlsonRSlit_euler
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
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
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


section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private theorem regCarlsonRSlit_pair_inversion_of_right (t u v : ℂ) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonRSlit t (pair u v) (pair x y) =
      x ^ (t + v) * y ^ (t + u) *
        regCarlsonRSlit (-u - v - t) (pair v u) (pair x y) := by
  have hz : pair x y ∈ carlsonRVariableDomain := by
    intro i; fin_cases i <;> assumption
  have hx₀ := ne_zero_of_re_pos hx
  have hy₀ := ne_zero_of_re_pos hy
  have hxi : 0 < (x⁻¹).re := carlsonRVariableDomain_inv hz 0
  have hyi : 0 < (y⁻¹).re := carlsonRVariableDomain_inv hz 1
  have hi : (fun i => (pair x y i)⁻¹) = pair x⁻¹ y⁻¹ := by
    ext i; fin_cases i <;> rfl
  have h := regCarlsonRSlit_euler t (pair u v) (carlsonRVariableDomain_subset_slitDomain hz)
  simp only [sum_pair, Fin.prod_univ_two, pair_zero, pair_one, hi,
    show -(u + v) - t = -u - v - t by ring] at h
  rw [h, regCarlsonRSlit_normalize_first _ _ hxi hyi,
    ← regCarlsonRSlit_pair_swap (-u - v - t) v u
      (carlsonRightHalfPlane_subset_slitPlane hx) (carlsonRightHalfPlane_subset_slitPlane hy),
    regCarlsonRSlit_normalize_first _ _ hy hx, inv_div_inv]
  have hc : x ^ (-u) * y ^ (-v) * (x⁻¹) ^ (-u - v - t) =
      x ^ (t + v) * y ^ (t + u) * y ^ (-u - v - t) := by
    simp only [cpow_def_of_ne_zero hx₀, cpow_def_of_ne_zero hy₀,
      cpow_def_of_ne_zero (inv_ne_zero hx₀),
      log_inv x (slitPlane_arg_ne_pi (carlsonRightHalfPlane_subset_slitPlane hx)), ← exp_add]
    congr 1
    ring
  linear_combination hc * regCarlsonRSlit (-u - v - t) (pair u v) (pair 1 (x / y))
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    regCarlsonRSlit t (pair u v) (pair x y) =
      x ^ (t + v) * y ^ (t + u) *
        regCarlsonRSlit (-u - v - t) (pair v u) (pair x y) := by
  have hright : AnalyticOnNhd ℂ (fun z : Fin 2 → ℂ =>
      z 0 ^ (t + v) * z 1 ^ (t + u) * regCarlsonRSlit (-u - v - t) (pair v u) z)
      carlsonRSlitDomain := by
    intro z hz
    have hcoord (i : Fin 2) : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w i) z :=
      (analyticAt_pi_iff.mp analyticAt_id) i
    exact (((hcoord 0).cpow analyticAt_const (hz 0)).mul
      ((hcoord 1).cpow analyticAt_const (hz 1))).mul
        (analyticOnNhd_regCarlsonRSlit (-u - v - t) (pair v u) z hz)
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    (analyticOnNhd_regCarlsonRSlit t (pair u v)) hright ?_ hz
  intro z hz
  have heq : pair (z 0) (z 1) = z := by ext i; fin_cases i <;> rfl
  simpa only [heq] using regCarlsonRSlit_pair_inversion_of_right t u v (hz 0) (hz 1)
end DirichletTransform.TwoVariable
