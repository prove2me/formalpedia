-- Prove2me | solution 1 for DirichletTransform.exists_regDirichletContinuation_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:18:28.930604+00:00
-- url     : https://prove2.me/submissions/9b00c813-09b3-4a63-957c-69ec3a7cbd14

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_a5.hex_4d.Thm_MeasureTheory_Measure_stdSimplexMeasure_unique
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
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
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


attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Unique ι]
    {f : (ι → ℝ) → ℂ} (_hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    ∃ F : (ι → ℂ) → ℂ,
      AnalyticOn ℂ F Set.univ ∧
        Set.EqOn F (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by
  let ones : ι → ℝ := fun _ => 1
  refine ⟨fun b => f ones * (Gamma (b default))⁻¹, ?_, ?_⟩
  · intro b _
    have hproj : AnalyticAt ℂ (fun c : ι → ℂ => c default) b :=
      (ContinuousLinearMap.proj (default : ι) : (ι → ℂ) →L[ℂ] ℂ).analyticAt b
    have hG : AnalyticAt ℂ (fun z : ℂ => (Gamma z)⁻¹) (b default) :=
      differentiable_one_div_Gamma.analyticAt _
    exact (analyticAt_const.mul (hG.comp_of_eq hproj rfl)).analyticWithinAt
  · intro b hb
    have hdirac : Measure.stdSimplexMeasure (ι := ι) = Measure.dirac ones :=
      Measure.stdSimplexMeasure_unique
    have hones : ones ∈ Convexity.StdSimplex.coordinateSet ℝ ι := by
      simp [ones, Convexity.StdSimplex.coordinateSet]
    change f ones * (Gamma (b default))⁻¹ =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, regDirichletDensity b u * f u ∂Measure.stdSimplexMeasure
    rw [hdirac]
    have hinter : ones ∈ stdSimplexInterior :=
      ⟨hones, fun _ => by simp [ones]⟩
    rw [MeasureTheory.setIntegral_dirac]
    simp [regDirichletDensity, hinter, ones, Unique.eq_default, mul_comm, hones]
end DirichletTransform
