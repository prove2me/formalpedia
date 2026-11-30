-- Prove2me | solution 1 for DirichletTransform.regCarlsonDirichletAverage_tangent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:37:10.951708+00:00
-- url     : https://prove2.me/submissions/06f78901-5423-4d9f-957c-9b15d0c24fdd

module
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_e3.hex_15.Thm_DirichletTransform_carlsonSimplexCLM_tangent
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_cf.hex_f2.Thm_DirichletTransform_hasFDerivAt_carlsonSimplex
public import Theorems.hex_26.hex_7d.Thm_DirichletTransform_isPreconnected_dirichletConvergenceRegion
public import Theorems.hex_02.hex_b6.Thm_DirichletTransform_regDirichletIntegral_tangent_ibp
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_da.hex_43.Thm_ProbabilityTheory_regDirichletIntegral_analyticOn
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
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
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonDirichletAverage
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma carlson_tangent_fderiv
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {z : ι → ℂ} (hz : Set.range z ⊆ Ω) (i j : ι)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    fderiv ℝ (fun u => f (carlsonAffineForm z u)) u (Pi.single i 1 - Pi.single j 1) =
      (z i - z j) * deriv f (carlsonAffineForm z u) := by
  have hmem := convexHull_min hz hΩconv (carlsonAffineForm_mem_convexHull z hu)
  have hd := (hf _ hmem).differentiableAt.hasDerivAt.comp_hasFDerivAt u
    (hasFDerivAt_carlsonSimplex z u)
  erw [hd.fderiv]
  simp [carlsonSimplexCLM_tangent, mul_comm]
private lemma continuousOn_carlson_comp
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : ContinuousOn f Ω)
    {z : ι → ℂ} (hz : Set.range z ⊆ Ω) :
    ContinuousOn (fun u => f (carlsonAffineForm z u)) (Convexity.StdSimplex.coordinateSet ℝ ι) :=
  hf.comp (continuous_carlsonAffineForm z).continuousOn
    (fun _ hu => convexHull_min hz hΩconv (carlsonAffineForm_mem_convexHull z hu))
omit [Fintype ι] in
private lemma addDirichletUnit_eq_add_single (b : ι → ℂ) (i : ι) :
    addDirichletUnit b i = b + Pi.single i 1 := by
  ext k
  by_cases h : k = i <;> simp [addDirichletUnit, h]
end DirichletTransform
end CarlsonDirichletAverage
end
end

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
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i j : ι) (hij : i ≠ j) :
    (z i - z j) * regCarlsonDirichletAverage (addDirichletUnit (addDirichletUnit b j) i)
      z (deriv f) =
      regCarlsonDirichletAverage (addDirichletUnit b i) z f -
        regCarlsonDirichletAverage (addDirichletUnit b j) z f := by
  have hc := continuousOn_carlson_comp hΩconv hf.continuousOn hz
  have hdc := continuousOn_carlson_comp hΩconv hf.deriv.continuousOn hz
  have ha (g : ℂ → ℂ) (hg : ContinuousOn (fun u => g (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι)) : AnalyticOnNhd ℂ
      (fun b => regCarlsonDirichletAverage b z g) mvBetaConvergent :=
    isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp (regDirichletIntegral_analyticOn hg)
  have hs (k : ι) (c : ι → ℂ) : AnalyticAt ℂ (fun b => addDirichletUnit b k) c := by
    simp_rw [addDirichletUnit_eq_add_single]
    exact analyticAt_id.add analyticAt_const
  have hleft : AnalyticOnNhd ℂ (fun b => (z i - z j) *
      regCarlsonDirichletAverage (addDirichletUnit (addDirichletUnit b j) i) z (deriv f))
      mvBetaConvergent := by
    intro b hb
    exact analyticAt_const.mul (((ha _ hdc) _
      (addDirichletUnit_mem_mvBetaConvergent (addDirichletUnit_mem_mvBetaConvergent hb j) i)).comp_of_eq
        ((hs i _).comp_of_eq (hs j b) rfl) rfl)
  have hright : AnalyticOnNhd ℂ (fun b =>
      regCarlsonDirichletAverage (addDirichletUnit b i) z f -
      regCarlsonDirichletAverage (addDirichletUnit b j) z f) mvBetaConvergent := by
    intro b hb
    exact (((ha _ hc) _ (addDirichletUnit_mem_mvBetaConvergent hb i)).comp_of_eq (hs i b) rfl).sub
      (((ha _ hc) _ (addDirichletUnit_mem_mvBetaConvergent hb j)).comp_of_eq (hs j b) rfl)
  apply hleft.eqOn_of_preconnected_of_eventuallyEq hright
    (by simpa using isPreconnected_dirichletConvergenceRegion (ι := ι) 0)
    (z₀ := fun _ => 3) (by intro k; norm_num) _ hb
  have hev : ∀ᶠ b : ι → ℂ in nhds (fun _ => 3), ∀ k, 2 < (b k).re := by
    apply Filter.eventually_all.mpr
    intro k
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply k))).eventually_mem
      (by norm_num)
  filter_upwards [hev] with b hb
  let q := addDirichletUnit (addDirichletUnit b j) i
  have hraise (c : ι → ℂ) (k : ι) (hc : ∀ l, 2 < (c l).re) :
      ∀ l, 2 < (addDirichletUnit c k l).re := by
    intro l
    by_cases hl : l = k
    · subst l
      simp only [addDirichletUnit, Function.update_self, add_re, one_re]
      linarith [hc k]
    · simpa [addDirichletUnit, hl] using hc l
  have hq : ∀ k, 2 < (q k).re := by
    exact hraise _ i (hraise _ j hb)
  have hdiff : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      DifferentiableAt ℝ (fun u => f (carlsonAffineForm z u)) u := by
    intro u hu
    have hd := (hf _ (convexHull_min hz hΩconv (carlsonAffineForm_mem_convexHull z hu))).differentiableAt
    exact (hd.restrictScalars ℝ).comp u (hasFDerivAt_carlsonSimplex z u).differentiableAt
  have heq {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :=
    carlson_tangent_fderiv hΩconv hf hz i j hu
  have hdf : ContinuousOn (fun u => fderiv ℝ (fun u => f (carlsonAffineForm z u)) u
      (Pi.single i 1 - Pi.single j 1)) (Convexity.StdSimplex.coordinateSet ℝ ι) :=
    (continuousOn_const.mul hdc).congr (fun u hu => heq hu)
  have H := regDirichletIntegral_tangent_ibp j ⟨i, hij⟩ q hq hdiff hdf
  have hqi : q - Pi.single i 1 = addDirichletUnit b j := by
    simp [q, addDirichletUnit_eq_add_single]
  have hqj : q - Pi.single j 1 = addDirichletUnit b i := by
    simp [q, addDirichletUnit_eq_add_single]; abel
  rw [hqi, hqj] at H
  rw [show regDirichletIntegral q (fun u => fderiv ℝ (fun u => f (carlsonAffineForm z u)) u
      (Pi.single i 1 - Pi.single j 1)) =
      (z i - z j) * regCarlsonDirichletAverage q z (deriv f) from by
    unfold regCarlsonDirichletAverage regDirichletIntegral
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
    intro u hu
    calc
      _ = regDirichletDensity q u * ((z i - z j) * deriv f (carlsonAffineForm z u)) := by
        exact congrArg (fun w : ℂ => regDirichletDensity q u * w) (heq hu)
      _ = _ := by ring] at H
  exact H
end DirichletTransform
