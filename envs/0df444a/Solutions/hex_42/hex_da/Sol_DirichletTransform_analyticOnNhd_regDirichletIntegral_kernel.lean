-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regDirichletIntegral_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:35:33.020468+00:00
-- url     : https://prove2.me/submissions/916e4189-24d5-4a72-9773-f53670413c60

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Theorems.hex_30.hex_e0.Thm_DirichletTransform_continuousOn_complexSimplexKernel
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
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {U : Set (κ → ℂ)} (hU : IsOpen U) {W : Set ((κ → ℂ) × (ι → ℂ))}
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (fun z => regDirichletIntegral b (fun u => H (z, fun i => (u i : ℂ)))) U := by
  let K := Convexity.StdSimplex.coordinateSet ℝ ι
  let μ := (MeasureTheory.Measure.stdSimplexMeasure (ι := ι)).restrict K
  let D := fun (z : κ → ℂ) (u : ι → ℝ) => (fderiv ℂ H (z, fun i => (u i : ℂ))).comp
    (ContinuousLinearMap.inl ℂ (κ → ℂ) (ι → ℂ))
  have hK : IsCompact K := Convexity.StdSimplex.isCompact_coordinateSet ℝ ι
  have hc := continuousOn_complexSimplexKernel hH.continuousOn hW
  have hD : ContinuousOn (fun p : (κ → ℂ) × (ι → ℝ) => D p.1 p.2) (U ×ˢ K) := by
    exact (hH.fderiv.continuousOn.comp (by fun_prop)
      (fun p hp => hW p.1 hp.1 p.2 hp.2)).clm_comp continuousOn_const
  have hd : Integrable (regDirichletDensity b) μ := by
    change IntegrableOn (fun u => regDirichletDensity b u) K stdSimplexMeasure
    simpa only [mul_one] using integrableOn_regDirichletDensity_mul b hb
      (continuousOn_const : ContinuousOn (fun _ : ι → ℝ => (1 : ℂ)) K)
  have hslice {z : κ → ℂ} (hz : z ∈ U) :
      ContinuousOn (fun u => H (z, fun i => (u i : ℂ))) K :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hz, hu⟩)
  change AnalyticOnNhd ℂ (fun z => ∫ u, regDirichletDensity b u *
    H (z, fun i => (u i : ℂ)) ∂μ) U
  apply analyticOnNhd_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := fun z u => regDirichletDensity b u * H (z, fun i => (u i : ℂ))) hU
  intro z hz
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z r).prod hK).bddAbove_image
    (hD.mono (Set.prod_mono hball Subset.rfl)).norm
  refine ⟨closedBall z r, (fun u => ‖regDirichletDensity b u‖ * M),
    (fun y u => regDirichletDensity b u • D y u), closedBall_mem_nhds z hr, ?_,
    integrableOn_regDirichletDensity_mul b hb (hslice hz), ?_, ?_, hd.norm.mul_const M, ?_⟩
  · filter_upwards [hU.mem_nhds hz] with y hy
    exact (integrableOn_regDirichletDensity_mul b hb (hslice hy)).aestronglyMeasurable
  · exact hd.aestronglyMeasurable.smul
      ((hD.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun u hu => ⟨hz, hu⟩)).aestronglyMeasurable hK.measurableSet)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
    intro y hy
    rw [norm_smul]
    have hDu : ‖D y u‖ ≤ M := hM ⟨(y, u), ⟨hy, hu⟩, rfl⟩
    exact mul_le_mul_of_nonneg_left hDu (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
    intro y hy
    have hcomp : HasFDerivAt (fun v : κ → ℂ => H (v, fun i => (u i : ℂ))) (D y u) y :=
      ((hH _ (hW y (hball hy) u hu)).differentiableAt.hasFDerivAt).comp y
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) y (fun i => (u i : ℂ)))
    exact hcomp.const_mul (regDirichletDensity b u)
end DirichletTransform
