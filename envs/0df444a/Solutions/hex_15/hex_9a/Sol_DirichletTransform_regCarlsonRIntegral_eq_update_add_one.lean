-- Prove2me | solution 1 for DirichletTransform.regCarlsonRIntegral_eq_update_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:34:18.882235+00:00
-- url     : https://prove2.me/submissions/4305c8bb-c6aa-4e70-9885-b551959d05a6

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Theorems.hex_1c.hex_d4.Thm_DirichletTransform_regCarlsonRIntegral_eq_sum_update_add_one
public import Theorems.hex_ba.hex_a8.Thm_DirichletTransform_regCarlsonRIntegral_add_one_eq_sum_mul_update
public import Theorems.hex_c9.hex_5a.Thm_DirichletTransform_regCarlsonRIntegral_tangent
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
public import Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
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
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma sum_addDirichletUnit_mul (b : ι → ℂ) (i : ι) (f : ι → ℂ) :
    ∑ j, addDirichletUnit b i j * f j = (∑ j, b j * f j) + f i := by
  have hterm (j : ι) : addDirichletUnit b i j * f j =
      b j * f j + if j = i then f i else 0 := by
    by_cases hji : j = i <;> simp [addDirichletUnit, hji, add_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp
end DirichletTransform
end CarlsonR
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
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    regCarlsonRIntegral t b z =
      ((∑ j, b j) + t) * regCarlsonRIntegral t (addDirichletUnit b i) z -
        t * z i * regCarlsonRIntegral (t - 1) (addDirichletUnit b i) z := by
  let q := addDirichletUnit b i
  let F : ι → ℂ := fun j ↦ regCarlsonRIntegral (t - 1) (addDirichletUnit q j) z
  have hq := addDirichletUnit_mem_mvBetaConvergent hb i
  have hfirst := regCarlsonRIntegral_eq_sum_update_add_one (t - 1) hq hz
  have hsecond := regCarlsonRIntegral_add_one_eq_sum_mul_update (t - 1) hq hz
  change regCarlsonRIntegral (t - 1) q z = ∑ j, q j * F j at hfirst
  change regCarlsonRIntegral (t - 1 + 1) q z = ∑ j, q j * z j * F j at hsecond
  rw [sub_add_cancel] at hsecond
  rw [sum_addDirichletUnit_mul b i F] at hfirst
  simp_rw [mul_assoc] at hsecond
  rw [sum_addDirichletUnit_mul b i (fun j ↦ z j * F j)] at hsecond
  have htangent := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ ↦ congrArg (fun w : ℂ ↦ b j * w)
      (regCarlsonRIntegral_tangent t hb hz i j))
  change (∑ j, b j * ((z i - z j) * (t * F j))) =
    ∑ j, b j * (regCarlsonRIntegral t q z -
      regCarlsonRIntegral t (addDirichletUnit b j) z) at htangent
  have hsum := regCarlsonRIntegral_eq_sum_update_add_one t hb hz
  change regCarlsonRIntegral t b z =
    ∑ j, b j * regCarlsonRIntegral t (addDirichletUnit b j) z at hsum
  have hleft : (∑ j, b j * ((z i - z j) * (t * F j))) =
      t * z i * (∑ j, b j * F j) - t * ∑ j, b j * (z j * F j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hleft] at htangent
  simp_rw [mul_sub] at htangent
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hsum] at htangent
  change regCarlsonRIntegral t b z =
    ((∑ j, b j) + t) * regCarlsonRIntegral t q z -
      t * z i * regCarlsonRIntegral (t - 1) q z
  linear_combination t * z i * hfirst - t * hsecond + htangent
end DirichletTransform
