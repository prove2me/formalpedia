-- Prove2me | Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
-- name    : Carlson_R_SlitContinuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:38:05.333453+00:00
-- url     : https://prove2.me/theorems/cc44db1d-634c-5cce-9490-56f83f02108f
-- title:
--   Slit Continuation
-- statement:
--   Definitions and structural lemmas for Slit Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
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
public import Theorems.hex_82.hex_3b.Thm_DirichletTransform_analyticOnNhd_carlsonRUnitIntervalIntegral_slit
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_ae.hex_47.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq_gamma_mul_continued
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_1e.hex_f9.Thm_DirichletTransform_regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit
public import Theorems.hex_50.hex_58.Thm_DirichletTransform_regCarlsonRContinued_eq_sum_addDirichletUnit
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
open Complex Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def IsCarlsonRSlitContinuation (t : ℂ) (b : ι → ℂ) (F : (ι → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ F carlsonRSlitDomain ∧
    ∀ z (hz : z ∈ carlsonRVariableDomain), F z = regCarlsonRContinued t z hz b
theorem exists_slitContinuation_of_strip (t : ℂ) (b : ι → ℂ)
    (ht : t.re < 0) (hb : 0 < ((∑ i, b i) + t).re) :
    ∃ F, IsCarlsonRSlitContinuation t b F := by
  let a := -t
  let a' := (∑ i, b i) + t
  have ha : 0 < a.re := by simpa [a] using neg_pos.mpr ht
  have ha' : 0 < a'.re := hb
  refine ⟨fun z => carlsonRUnitIntervalIntegral a a' b z / (Gamma a * Gamma a'),
    (analyticOnNhd_carlsonRUnitIntervalIntegral_slit a a' b ha ha').div_const, ?_⟩
  intro z hz
  dsimp only
  rw [carlsonRUnitIntervalIntegral_eq_gamma_mul_continued ha ha'
    (show a + a' = ∑ i, b i by dsimp [a, a']; ring) hz]
  have hG := mul_ne_zero (Gamma_ne_zero_of_re_pos ha) (Gamma_ne_zero_of_re_pos ha')
  rw [mul_comm, mul_div_cancel_right₀ _ hG]
  simp [a]
theorem exists_slitContinuation_raise_b (t : ℂ) (b : ι → ℂ)
    (h : ∀ i, ∃ F, IsCarlsonRSlitContinuation t (addDirichletUnit b i) F) :
    ∃ F, IsCarlsonRSlitContinuation t b F := by
  choose F hF using h
  refine ⟨fun z => ∑ i, b i * F i z, ?_, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hF i |>.1 z hz)
  · intro z hz
    simp_rw [show ∀ i, F i z = regCarlsonRContinued t z hz (addDirichletUnit b i)
      from fun i => (hF i).2 z hz]
    exact (regCarlsonRContinued_eq_sum_addDirichletUnit t b hz).symm
theorem exists_slitContinuation_raise_t (t : ℂ) (b : ι → ℂ)
    (h : ∀ i, ∃ F, IsCarlsonRSlitContinuation (t - 1) (addDirichletUnit b i) F) :
    ∃ F, IsCarlsonRSlitContinuation t b F := by
  choose F hF using h
  refine ⟨fun z => ∑ i, b i * z i * F i z, ?_, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_const.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt z)).mul
        ((hF i).1 z hz)
  · intro z hz
    simp_rw [show ∀ i, F i z = regCarlsonRContinued (t - 1) z hz (addDirichletUnit b i)
      from fun i => (hF i).2 z hz]
    simpa using (regCarlsonRContinued_add_one_eq_sum_mul_addDirichletUnit (t - 1) b hz).symm
theorem exists_carlsonRSlitContinuation (t : ℂ) (b : ι → ℂ) :
    ∃ F, IsCarlsonRSlitContinuation t b F := by
  have hshift (n m : ℕ) : ∀ (t : ℂ) (b : ι → ℂ),
      t.re < n → 0 < ((∑ i, b i) + t).re + m →
      ∃ F, IsCarlsonRSlitContinuation t b F := by
    induction n with
    | zero =>
      induction m with
      | zero =>
        intro t b ht hb
        exact exists_slitContinuation_of_strip t b (by simpa using ht) (by simpa using hb)
      | succ m ih =>
        intro t b ht hb
        apply exists_slitContinuation_raise_b t b
        intro i
        apply ih t (addDirichletUnit b i) ht
        simp only [sum_addDirichletUnit, add_re, one_re, Nat.cast_add, Nat.cast_one] at *
        linarith
    | succ n ih =>
      intro t b ht hb
      apply exists_slitContinuation_raise_t t b
      intro i
      apply ih (t - 1) (addDirichletUnit b i)
      · simp only [sub_re, one_re, Nat.cast_add, Nat.cast_one] at *
        linarith
      · simp only [sum_addDirichletUnit, add_re, sub_re, one_re] at *
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt t.re
  obtain ⟨m, hm⟩ := exists_nat_gt (-((∑ i, b i) + t).re)
  exact hshift n m t b hn (by linarith)
def regCarlsonRSlit (t : ℂ) (b z : ι → ℂ) : ℂ :=
  (exists_carlsonRSlitContinuation t b).choose z
def carlsonRSlit (t : ℂ) (b z : ι → ℂ) : ℂ :=
  Gamma (∑ i, b i) * regCarlsonRSlit t b z
end DirichletTransform


