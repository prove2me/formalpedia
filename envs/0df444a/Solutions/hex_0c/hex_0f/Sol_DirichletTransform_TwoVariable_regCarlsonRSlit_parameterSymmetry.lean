-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonRSlit_parameterSymmetry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:39.678062+00:00
-- url     : https://prove2.me/submissions/ccb5116e-83a3-4079-859c-ca98941b4b69

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Theorems.hex_d2.hex_8f.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__zero_left_6bc1759c8af1
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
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
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_f6.hex_34.Thm_DirichletTransform_analyticAt_regCarlsonRSlit_comp
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_70.hex_d3.Thm_DirichletTransform_hasSum_regCarlsonRIntegral_near_one
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_95.hex_fc.Thm_DirichletTransform_regCarlsonRSlit_eq_integral
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_b4.hex_0e.Thm_P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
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
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private theorem analyticAt_coordinate (p : Fin 3 → ℂ) (i : Fin 3) :
    AnalyticAt ℂ (fun q : Fin 3 → ℂ => q i) p :=
  (analyticAt_pi_iff.mp analyticAt_id) i
private theorem parameterSymmetry_native_near_one (a u v y : ℂ)
    (hb : pair u v ∈ mvBetaConvergent)
    (hB : pair (u + v - a) a ∈ mvBetaConvergent) (hy : ‖y‖ < 1) :
    regCarlsonRIntegral (-a) (pair u v) (pair 1 (1 - y)) =
      regCarlsonRIntegral (-v) (pair (u + v - a) a) (pair 1 (1 - y)) := by
  have hnode : ∀ i, ‖pair 0 y i‖ < 1 := by
    intro i; fin_cases i
    · simp [pair]
    · exact hy
  have h₁ := hasSum_regCarlsonRIntegral_near_one a (pair u v) (pair 0 y) hb hnode
  have h₂ := hasSum_regCarlsonRIntegral_near_one v (pair (u + v - a) a) (pair 0 y) hB hnode
  have heq : (fun n : ℕ => (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) *
      regCarlsonR n (pair 0 y) (pair u v)) =
      (fun n => (ascPochhammer ℂ n).eval v / (n.factorial : ℂ) *
      regCarlsonR n (pair 0 y) (pair (u + v - a) a)) := by
    funext n
    change _ * regRPolynomial n u v 0 y = _ * regRPolynomial n (u + v - a) a 0 y
    rw [regRPolynomial_eq_numerator₂_mul_one_div_Gamma,
      regRPolynomial_eq_numerator₂_mul_one_div_Gamma,
      carlsonRPolynomialNumerator₂_zero_left, carlsonRPolynomialNumerator₂_zero_left]
    rw [sub_add_cancel]
    ring
  rw [heq] at h₁
  have hn : (fun i => 1 - pair 0 y i) = pair 1 (1 - y) := by
    ext i; fin_cases i <;> simp [pair]
  simpa only [hn] using h₁.unique h₂
private theorem parameterSymmetry_near_one (a u v y : ℂ) (hy : ‖y‖ < 1) :
    regCarlsonRSlit (-a) (pair u v) (pair 1 (1 - y)) =
      regCarlsonRSlit (-v) (pair (u + v - a) a) (pair 1 (1 - y)) := by
  have hz : pair 1 (1 - y) ∈ carlsonRVariableDomain := by
    intro i; fin_cases i
    · change 0 < (1 : ℂ).re
      norm_num
    · change 0 < (1 - y).re
      have := re_le_norm y
      simp only [sub_re, one_re]
      linarith
  have hs := carlsonRVariableDomain_subset_slitDomain hz
  let B : (Fin 3 → ℂ) → Fin 2 → ℂ := fun p => pair (p 1 + p 2 - p 0) (p 0)
  have hB (p : Fin 3 → ℂ) : AnalyticAt ℂ B p := by
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact ((analyticAt_coordinate p 1).add (analyticAt_coordinate p 2)).sub (analyticAt_coordinate p 0)
    · exact analyticAt_coordinate p 0
  have hb (p : Fin 3 → ℂ) : AnalyticAt ℂ (fun q => pair (q 1) (q 2)) p := by
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact analyticAt_coordinate p 1
    · exact analyticAt_coordinate p 2
  have hleft : AnalyticOnNhd ℂ (fun p : Fin 3 → ℂ =>
      regCarlsonRSlit (-(p 0)) (pair (p 1) (p 2)) (pair 1 (1 - y))) univ :=
    fun p _ => analyticAt_regCarlsonRSlit_comp (analyticAt_coordinate p 0).neg
      (hb p) analyticAt_const hs
  have hright : AnalyticOnNhd ℂ (fun p : Fin 3 → ℂ =>
      regCarlsonRSlit (-(p 2)) (B p) (pair 1 (1 - y))) univ :=
    fun p _ => analyticAt_regCarlsonRSlit_comp (analyticAt_coordinate p 2).neg
      (hB p) analyticAt_const hs
  have heq := hleft.eq_of_eventuallyEq hright (z₀ := fun _ => 1) (by
    have hl := (hb (fun _ => 1)).continuousAt.tendsto.eventually
      (isOpen_mvBetaConvergent.mem_nhds (by intro i; fin_cases i <;> norm_num [pair]))
    have hr := (hB (fun _ => 1)).continuousAt.tendsto.eventually
      (isOpen_mvBetaConvergent.mem_nhds (by intro i; fin_cases i <;> norm_num [B, pair]))
    filter_upwards [hl, hr] with p hp hP
    rw [regCarlsonRSlit_eq_integral _ hp hz, regCarlsonRSlit_eq_integral _ hP hz]
    exact parameterSymmetry_native_near_one (p 0) (p 1) (p 2) y hp hP hy)
  exact congrFun heq ![a, u, v]
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (a u v : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    regCarlsonRSlit (-a) (pair u v) (pair 1 w) =
      regCarlsonRSlit (-v) (pair (u + v - a) a) (pair 1 w) := by
  have hn {w : ℂ} (hw : w ∈ slitPlane) : pair 1 w ∈ carlsonRSlitDomain := by
    intro i; fin_cases i
    · simp [pair]
    · exact hw
  have hnode (w : ℂ) : AnalyticAt ℂ (fun w => pair 1 w) w := by
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact analyticAt_const
    · exact analyticAt_id
  have ha (t : ℂ) (b : Fin 2 → ℂ) :
      AnalyticOnNhd ℂ (fun w => regCarlsonRSlit t b (pair 1 w)) slitPlane :=
    fun w hw => analyticAt_regCarlsonRSlit_comp analyticAt_const analyticAt_const (hnode w) (hn hw)
  apply (ha (-a) (pair u v)).eqOn_of_preconnected_of_eventuallyEq
    (ha (-v) (pair (u + v - a) a))
    (starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected
    (show (1 : ℂ) ∈ slitPlane by simp) ?_ hw
  have hnear : ∀ᶠ w : ℂ in 𝓝 1, ‖1 - w‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [hnear] with w hw
  simpa using parameterSymmetry_near_one a u v (1 - w) hw
end DirichletTransform.TwoVariable
