-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonDirichletAverage_nodes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:41:31.70006+00:00
-- url     : https://prove2.me/submissions/a5616fc1-3b29-4e5e-8350-d7f854a288de

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_2a.hex_54.Def_Dirichlet_Average_Associated_Analytic
public import Theorems.hex_f8.hex_2a.Thm_AnalyticOnNhd_exists_cthickening_deriv_bound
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
public import Theorems.hex_54.hex_e6.Thm_DirichletTransform_carlsonAffineFormCLM_apply
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_ab.hex_93.Thm_DirichletTransform_dist_carlsonAffineForm_le_norm_sub
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_6b.hex_1d.Thm_DirichletTransform_norm_carlsonAffineFormCLM_le_one
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_5f.hex_7c.Thm_analyticOnNhd_integral_of_dominated_of_fderiv_le
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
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
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.sum_addDirichletUnit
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
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (fun z => regCarlsonDirichletAverage b z f)
      {z : ι → ℂ | Set.range z ⊆ Ω} := by
  classical
  let U : Set (ι → ℂ) := {z | Set.range z ⊆ Ω}
  have hU : IsOpen U := by
    rw [show U = Set.pi Set.univ (fun _ => Ω) by
      ext z
      simp [U, Set.range_subset_iff]]
    exact isOpen_set_pi Set.finite_univ fun _ _ => hΩopen
  let μ := (MeasureTheory.Measure.stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι)
  let F : (ι → ℂ) → (ι → ℝ) → ℂ := fun z u =>
    regDirichletDensity b u * f (carlsonAffineForm z u)
  let L : (ι → ℝ) → ((ι → ℂ) →L[ℂ] ℂ) := carlsonAffineFormCLM
  refine analyticOnNhd_integral_of_dominated_of_fderiv_le
    (μ := μ) (U := U) (F := F) hU ?_
  intro z hz
  let K : Set ℂ := convexHull ℝ (Set.range z)
  have hKcompact : IsCompact K := (Set.finite_range z).isCompact_convexHull ℝ
  have hKΩ : K ⊆ Ω := convexHull_min hz hΩconv
  obtain ⟨δ, hδ, hδΩ, C, hCnonneg, hC⟩ :=
    hf.exists_cthickening_deriv_bound hΩopen hKcompact hKΩ
  have hderivCont : ContinuousOn (deriv f) Ω := hf.deriv.continuousOn
  let s : Set (ι → ℂ) := Metric.ball z δ
  have hs : s ∈ nhds z := Metric.ball_mem_nhds z hδ
  let bound : (ι → ℝ) → ℝ := fun u => C * ‖regDirichletDensity b u‖
  let F' : (ι → ℂ) → (ι → ℝ) → ((ι → ℂ) →L[ℂ] ℂ) := fun y u =>
    regDirichletDensity b u • ((deriv f (carlsonAffineForm y u)) • L u)
  have hdens : Integrable (fun u => regDirichletDensity b u) μ := by
    change IntegrableOn (fun u => regDirichletDensity b u)
      (Convexity.StdSimplex.coordinateSet ℝ ι) MeasureTheory.Measure.stdSimplexMeasure
    simpa only [mul_one] using integrableOn_regDirichletDensity_mul b hb
      (continuousOn_const : ContinuousOn (fun _ : ι → ℝ => (1 : ℂ)) (Convexity.StdSimplex.coordinateSet ℝ ι))
  refine ⟨s, bound, F', hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hs] with y hy
    have hyU : Set.range y ⊆ Ω := by
      intro q hq
      obtain ⟨i, rfl⟩ := hq
      have hiK : z i ∈ K := by
        apply subset_convexHull ℝ
        exact Set.mem_range_self i
      have hy' : dist y z < δ := by simpa [s, Metric.mem_ball, dist_comm] using hy
      apply hδΩ
      exact Metric.mem_cthickening_of_dist_le (y i) (z i) δ K hiK
        ((dist_le_pi_dist y z i).trans (le_of_lt hy'))
    have hcont : ContinuousOn (fun u => f (carlsonAffineForm y u)) (Convexity.StdSimplex.coordinateSet ℝ ι) :=
      hf.continuousOn.comp (continuous_carlsonAffineForm y).continuousOn fun u hu =>
        (convexHull_min hyU hΩconv) (carlsonAffineForm_mem_convexHull y hu)
    exact (integrableOn_regDirichletDensity_mul b hb hcont).aestronglyMeasurable
  · change IntegrableOn (fun u => regDirichletDensity b u * f (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) MeasureTheory.Measure.stdSimplexMeasure
    exact integrableOn_regDirichletDensity_mul b hb
      (hf.continuousOn.comp (continuous_carlsonAffineForm z).continuousOn fun u hu =>
        hKΩ (carlsonAffineForm_mem_convexHull z hu))
  · have hcomp : ContinuousOn (fun u => deriv f (carlsonAffineForm z u))
        (Convexity.StdSimplex.coordinateSet ℝ ι) :=
      hderivCont.comp (continuous_carlsonAffineForm z).continuousOn fun u hu =>
        hKΩ (carlsonAffineForm_mem_convexHull z hu)
    have hL : Continuous (fun u : ι → ℝ => L u) := by
      dsimp only [L, carlsonAffineFormCLM]
      fun_prop
    have hcont : ContinuousOn (fun u =>
        (deriv f (carlsonAffineForm z u)) • L u) (Convexity.StdSimplex.coordinateSet ℝ ι) :=
      hcomp.smul hL.continuousOn
    exact hdens.aestronglyMeasurable.smul
      (hcont.aestronglyMeasurable (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet)
  · filter_upwards [self_mem_ae_restrict
      (μ := MeasureTheory.Measure.stdSimplexMeasure)
      (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet] with u hu
    intro y hy
    have hy' : dist y z < δ := by simpa [s, Metric.mem_ball, dist_comm] using hy
    have hbase : carlsonAffineForm z u ∈ K := carlsonAffineForm_mem_convexHull z hu
    have hnear : carlsonAffineForm y u ∈ Metric.cthickening δ K :=
      Metric.mem_cthickening_of_dist_le _ _ δ K hbase
        ((dist_carlsonAffineForm_le_norm_sub z y hu).trans (by
          simpa [dist_eq_norm] using le_of_lt hy'))
    dsimp only [F', bound]
    rw [norm_smul, norm_smul]
    calc
      ‖regDirichletDensity b u‖ *
          (‖deriv f (carlsonAffineForm y u)‖ * ‖L u‖) ≤
          ‖regDirichletDensity b u‖ * (C * 1) := by
            gcongr
            · exact hC _ hnear
            · exact norm_carlsonAffineFormCLM_le_one hu
      _ = C * ‖regDirichletDensity b u‖ := by ring
  · exact hdens.norm.const_mul C
  · filter_upwards [self_mem_ae_restrict
      (μ := MeasureTheory.Measure.stdSimplexMeasure)
      (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet] with u hu
    intro y hy
    have hy' : dist y z < δ := by simpa [s, Metric.mem_ball, dist_comm] using hy
    have hbase : carlsonAffineForm z u ∈ K := carlsonAffineForm_mem_convexHull z hu
    have hnear : carlsonAffineForm y u ∈ Metric.cthickening δ K :=
      Metric.mem_cthickening_of_dist_le _ _ δ K hbase
        ((dist_carlsonAffineForm_le_norm_sub z y hu).trans (by
          simpa [dist_eq_norm] using le_of_lt hy'))
    have hf' : HasDerivAt f (deriv f (carlsonAffineForm y u))
        (carlsonAffineForm y u) :=
      (hf _ (hδΩ hnear)).differentiableAt.hasDerivAt
    have hfL : HasDerivAt f (deriv f (carlsonAffineForm y u)) (L u y) := by
      simpa only [L, carlsonAffineFormCLM_apply] using hf'
    have hcomp := hfL.comp_hasFDerivAt y (L u).hasFDerivAt
    have hmul := hcomp.const_mul (regDirichletDensity b u)
    simpa only [F, F', L, Function.comp_apply, carlsonAffineFormCLM_apply,
      smul_eq_mul] using hmul
end DirichletTransform
