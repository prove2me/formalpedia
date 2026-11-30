-- Prove2me | solution 1 for DirichletTransform.regDirichletIntegral_tangent_ibp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:30:02.830479+00:00
-- url     : https://prove2.me/submissions/e2adf156-afd2-4898-9a60-f8b46937bdb8

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Theorems.hex_4f.hex_82.Thm_DirichletTransform_tsupport_dirichletChartDensity_subset
public import Theorems.hex_d3.hex_46.Thm_DirichletTransform_integral_dirichletChartDensity_mul
public import Theorems.hex_47.hex_2d.Thm_DirichletTransform_integrable_dirichletChartDensity_mul
public import Theorems.hex_96.hex_51.Thm_DirichletTransform_hasLineDerivAt_dirichletChartDensity
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_d5.hex_61.Thm_DirichletTransform_stdSimplexCoordMap_add_single
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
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
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (j : {j : ι // j ≠ i})
    (b : ι → ℂ) (hb : ∀ k, 2 < (b k).re) {f : (ι → ℝ) → ℂ}
    (hf : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι, DifferentiableAt ℝ f u)
    (hdf : ContinuousOn (fun u => fderiv ℝ f u (Pi.single (j : ι) 1 - Pi.single i 1))
      (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regDirichletIntegral b (fun u => fderiv ℝ f u (Pi.single (j : ι) 1 - Pi.single i 1)) =
      regDirichletIntegral (b - Pi.single i 1) f -
        regDirichletIntegral (b - Pi.single (j : ι) 1) f := by
  have hfc : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι) :=
    fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hb0 : b ∈ mvBetaConvergent := fun k => lt_trans (by norm_num) (hb k)
  have hblower (k : ι) : b - Pi.single k 1 ∈ mvBetaConvergent := by
    intro l
    by_cases hl : l = k
    · subst l
      simp only [Pi.sub_apply, Pi.single_eq_same, sub_re, one_re]
      linarith [hb k]
    · simpa [Pi.single_eq_of_ne hl] using hb0 l
  have h1 := integrable_dirichletChartDensity_mul i _ (hblower (j : ι)) hfc
  have h2 := integrable_dirichletChartDensity_mul i _ (hblower i) hfc
  have h3 := integrable_dirichletChartDensity_mul i b hb0 hdf
  have h4 := integrable_dirichletChartDensity_mul i b hb0 hfc
  have hline (x : {j : ι // j ≠ i} → ℝ) (hx : x ∈ tsupport (dirichletChartDensity i b)) :
      HasLineDerivAt ℝ (fun y => f (stdSimplexCoordMap i y))
        (fderiv ℝ f (stdSimplexCoordMap i x) (Pi.single (j : ι) 1 - Pi.single i 1))
        x (Pi.single j 1) := by
    have hd := (hf _ (tsupport_dirichletChartDensity_subset i b hx)).hasFDerivAt.hasLineDerivAt
      (Pi.single (j : ι) 1 - Pi.single i 1)
    simpa only [HasLineDerivAt, stdSimplexCoordMap_add_single] using hd
  have H := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ)
    (by simpa only [ContinuousLinearMap.mul_apply', sub_mul] using! h1.sub h2)
    h3 h4 (fun x _ => hasLineDerivAt_dirichletChartDensity i j b hb x) hline
  simp only [ContinuousLinearMap.mul_apply', sub_mul] at H
  rw [integral_sub h1 h2] at H
  erw [← integral_dirichletChartDensity_mul i b
    (fun u => fderiv ℝ f u (Pi.single (j : ι) 1 - Pi.single i 1))]
  simpa only [integral_dirichletChartDensity_mul, neg_sub] using H
end DirichletTransform
