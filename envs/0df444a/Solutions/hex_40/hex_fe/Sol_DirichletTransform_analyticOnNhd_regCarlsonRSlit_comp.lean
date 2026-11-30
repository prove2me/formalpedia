-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonRSlit_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:36:49.970329+00:00
-- url     : https://prove2.me/submissions/536901f9-a14a-4af2-ad82-e9adac36b0da

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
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
public import Theorems.hex_85.hex_99.Thm_DirichletTransform_analyticOnNhd_carlsonRUnitIntervalIntegral_comp
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_ab.hex_72.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq_gamma_mul_slit
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_82.hex_25.Thm_DirichletTransform_regCarlsonRSlit_add_one_eq_sum_mul_addDirichletUnit
public import Theorems.hex_95.hex_d2.Thm_DirichletTransform_regCarlsonRSlit_eq_sum_addDirichletUnit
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


section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
private theorem analyticAt_regCarlsonRSlit_comp_of_strip
    {U : Set (κ → ℂ)} {t : (κ → ℂ) → ℂ} {b z : (κ → ℂ) → ι → ℂ}
    (hU : IsOpen U) (ht : AnalyticOnNhd ℂ t U)
    (hb : AnalyticOnNhd ℂ b U) (hz : AnalyticOnNhd ℂ z U)
    (hslit : ∀ q ∈ U, z q ∈ carlsonRSlitDomain)
    {p : κ → ℂ} (hp : p ∈ U) (htp : (t p).re < 0)
    (hbp : 0 < ((∑ i, b p i) + t p).re) :
    AnalyticAt ℂ (fun q => regCarlsonRSlit (t q) (b q) (z q)) p := by
  let A : (κ → ℂ) → ℂ := fun q => -t q
  let B : (κ → ℂ) → ℂ := fun q => (∑ i, b q i) + t q
  have hA : AnalyticOnNhd ℂ A U := fun q hq => (ht q hq).neg
  have hB : AnalyticOnNhd ℂ B U := fun q hq =>
    (Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_pi_iff.mp (hb q hq)) i).add (ht q hq)
  have hevent : ∀ᶠ q in nhds p, q ∈ U ∧ 0 < (A q).re ∧ 0 < (B q).re := by
    filter_upwards [hU.mem_nhds hp,
      (Complex.continuous_re.continuousAt.comp (hA p hp).continuousAt).eventually_const_lt
        (show 0 < (A p).re by simpa [A] using neg_pos.mpr htp),
      (Complex.continuous_re.continuousAt.comp (hB p hp).continuousAt).eventually_const_lt hbp]
      with q hq hqa hqb
    exact ⟨hq, hqa, hqb⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hevent
  have hsub : Metric.ball p r ⊆ U := fun q hq => (hball hq).1
  have hI := analyticOnNhd_carlsonRUnitIntervalIntegral_comp Metric.isOpen_ball
    (hA.mono hsub) (hB.mono hsub) (hb.mono hsub) (hz.mono hsub)
    (fun q hq => (hball hq).2) (fun q hq => hslit q (hsub hq))
  have hΓA := (differentiable_one_div_Gamma.analyticAt (A p)).comp_of_eq (hA p hp) rfl
  have hΓB := (differentiable_one_div_Gamma.analyticAt (B p)).comp_of_eq (hB p hp) rfl
  apply ((hI p (Metric.mem_ball_self hr)).mul (hΓA.mul hΓB)).congr
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  symm
  change regCarlsonRSlit (t q) (b q) (z q) =
    carlsonRUnitIntervalIntegral (A q) (B q) (b q) (z q) *
      ((Gamma (A q))⁻¹ * (Gamma (B q))⁻¹)
  rw [carlsonRUnitIntervalIntegral_eq_gamma_mul_slit (hball hq).2.1 (hball hq).2.2
    (show A q + B q = ∑ i, b q i by dsimp [A, B]; ring) (hslit q (hsub hq))]
  have hga := Gamma_ne_zero_of_re_pos (hball hq).2.1
  have hgb := Gamma_ne_zero_of_re_pos (hball hq).2.2
  have hneg : -A q = t q := by simp [A]
  rw [hneg]
  field_simp
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {U : Set (κ → ℂ)} {t : (κ → ℂ) → ℂ} {b z : (κ → ℂ) → ι → ℂ}
    (hU : IsOpen U) (ht : AnalyticOnNhd ℂ t U)
    (hb : AnalyticOnNhd ℂ b U) (hz : AnalyticOnNhd ℂ z U)
    (hslit : ∀ p ∈ U, z p ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p => regCarlsonRSlit (t p) (b p) (z p)) U := by
  have hraise {b : (κ → ℂ) → ι → ℂ} (hb : AnalyticOnNhd ℂ b U) (i : ι) :
      AnalyticOnNhd ℂ (fun q => addDirichletUnit (b q) i) U := by
    intro p hp
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [addDirichletUnit, Function.update_self] using!
        ((analyticAt_pi_iff.mp (hb p hp)) i).add analyticAt_const
    · simpa only [addDirichletUnit, Function.update_of_ne hji] using
        (analyticAt_pi_iff.mp (hb p hp)) j
  have hshift (n m : ℕ) : ∀ (t : (κ → ℂ) → ℂ) (b : (κ → ℂ) → ι → ℂ),
      AnalyticOnNhd ℂ t U → AnalyticOnNhd ℂ b U → ∀ p ∈ U,
      (t p).re < n → 0 < ((∑ i, b p i) + t p).re + m →
      AnalyticAt ℂ (fun q => regCarlsonRSlit (t q) (b q) (z q)) p := by
    induction n with
    | zero =>
      induction m with
      | zero =>
        intro t b ht hb p hp htp hbp
        exact analyticAt_regCarlsonRSlit_comp_of_strip hU ht hb hz hslit hp
          (by simpa using htp) (by simpa using hbp)
      | succ m ih =>
        intro t b ht hb p hp htp hbp
        have hterm (i : ι) : AnalyticAt ℂ
            (fun q => regCarlsonRSlit (t q) (addDirichletUnit (b q) i) (z q)) p := by
          apply ih t _ ht (hraise hb i) p hp htp
          simp only [sum_addDirichletUnit, add_re, one_re, Nat.cast_add, Nat.cast_one] at *
          linarith
        apply (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
          ((analyticAt_pi_iff.mp (hb p hp)) i).mul (hterm i)).congr
        filter_upwards [hU.mem_nhds hp] with q hq
        exact (regCarlsonRSlit_eq_sum_addDirichletUnit (t q) (b q) (hslit q hq)).symm
    | succ n ih =>
      intro t b ht hb p hp htp hbp
      have hterm (i : ι) : AnalyticAt ℂ
          (fun q => regCarlsonRSlit (t q - 1) (addDirichletUnit (b q) i) (z q)) p := by
        apply ih _ _ (fun q hq => (ht q hq).sub analyticAt_const) (hraise hb i) p hp
        · simp only [Pi.sub_apply, sub_re, one_re, Nat.cast_add, Nat.cast_one] at *
          linarith
        · simp only [sum_addDirichletUnit, Pi.sub_apply, add_re, sub_re, one_re] at *
          linarith
      apply (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
        (((analyticAt_pi_iff.mp (hb p hp)) i).mul
          ((analyticAt_pi_iff.mp (hz p hp)) i)).mul (hterm i)).congr
      filter_upwards [hU.mem_nhds hp] with q hq
      simpa using (regCarlsonRSlit_add_one_eq_sum_mul_addDirichletUnit
        (t q - 1) (b q) (hslit q hq)).symm
  intro p hp
  obtain ⟨n, hn⟩ := exists_nat_gt (t p).re
  obtain ⟨m, hm⟩ := exists_nat_gt (-((∑ i, b p i) + t p).re)
  exact hshift n m t b ht hb p hp hn (by linarith)
end DirichletTransform
