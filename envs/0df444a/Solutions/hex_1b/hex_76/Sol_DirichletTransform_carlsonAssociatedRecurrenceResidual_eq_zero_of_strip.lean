-- Prove2me | solution 1 for DirichletTransform.carlsonAssociatedRecurrenceResidual_eq_zero_of_strip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:52:26.576138+00:00
-- url     : https://prove2.me/submissions/b90eaaa7-d51d-4c86-9d0f-348962de7576

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Theorems.hex_3e.hex_a1.Thm_DirichletTransform_analyticOnNhd_carlsonAssociatedRecurrenceResidual_exponent
public import Theorems.hex_d4.hex_31.Thm_DirichletTransform_analyticOnNhd_carlsonAssociatedRecurrenceResidual_parameters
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
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_26.hex_7d.Thm_DirichletTransform_isPreconnected_dirichletConvergenceRegion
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
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    (hstrip : ∀ (a : ℂ) (b : ι → ℂ), b ∈ mvBetaConvergent →
      0 < a.re → (Fintype.card ι : ℝ) < ((∑ i, b i) - a).re →
      carlsonAssociatedRecurrenceResidual a b z = 0)
    (a : ℂ) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    carlsonAssociatedRecurrenceResidual a b z = 0 := by
  have hlarge (c : ι → ℂ) (hc : c ∈ mvBetaConvergent)
      (hct : (Fintype.card ι : ℝ) < (∑ i, c i).re) :
      ∀ w, carlsonAssociatedRecurrenceResidual w c z = 0 := by
    let w₀ : ℂ := (((∑ i, c i).re - Fintype.card ι) / 2 : ℝ)
    have hw₀ : 0 < w₀.re := by dsimp [w₀]; linarith
    have hc₀ : (Fintype.card ι : ℝ) < ((∑ i, c i) - w₀).re := by
      simp only [sub_re, w₀, ofReal_re]; linarith
    have hlocal : (fun w ↦ carlsonAssociatedRecurrenceResidual w c z) =ᶠ[nhds w₀]
        (fun _ ↦ 0) := by
      have hpos := (isOpen_lt continuous_const Complex.continuous_re).eventually_mem hw₀
      have hsum := (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_const.sub continuous_id))).eventually_mem hc₀
      filter_upwards [hpos, hsum] with w hw hcw
      exact hstrip w c hc hw hcw
    have heq := (analyticOnNhd_carlsonAssociatedRecurrenceResidual_exponent hc hz).eq_of_eventuallyEq
      analyticOnNhd_const hlocal
    intro w
    exact congrFun heq w
  have hlocal : (fun c ↦ carlsonAssociatedRecurrenceResidual a c z) =ᶠ[nhds (fun _ ↦ (2 : ℂ))]
      (fun _ ↦ 0) := by
    have hev : ∀ᶠ c : ι → ℂ in nhds (fun _ ↦ 2), ∀ i, 1 < (c i).re := by
      apply Filter.eventually_all.mpr
      intro i
      exact (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))).eventually_mem
        (by norm_num)
    filter_upwards [hev] with c hc
    apply hlarge c (fun i ↦ lt_trans zero_lt_one (hc i)) _ a
    have hsum := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun _ : ι ↦ (1 : ℝ)) (g := fun i ↦ (c i).re)
      (fun i _ ↦ (hc i).le) (by obtain ⟨i⟩ := ‹Nonempty ι›; exact ⟨i, Finset.mem_univ i, hc i⟩)
    simpa using hsum
  exact (analyticOnNhd_carlsonAssociatedRecurrenceResidual_parameters a hz).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const
    (by simpa using isPreconnected_dirichletConvergenceRegion (ι := ι) 0)
    (z₀ := fun _ ↦ 2) (by intro i; norm_num) hlocal hb
end DirichletTransform
