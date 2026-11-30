-- Prove2me | solution 1 for DirichletTransform.carlsonRUnitIntervalIntegral_eq_of_norm_one_sub_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:45:44.454872+00:00
-- url     : https://prove2.me/submissions/e15edecd-6d07-4db2-9b10-09fb60814fe5

module
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Theorems.hex_70.hex_d3.Thm_DirichletTransform_hasSum_regCarlsonRIntegral_near_one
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
public import Theorems.hex_f2.hex_3a.Thm_DirichletTransform_hasSum_carlsonRPolynomialNumerator_div_factorial
public import Theorems.hex_16.hex_74.Thm_DirichletTransform_regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_89.hex_df.Thm_DirichletTransform_summable_carlsonRPolynomialNumerator_div_factorial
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
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma betaIntegral_add_nat_left (a a' : ℂ) (n : ℕ)
    (ha : 0 < a.re) (ha' : 0 < a'.re) :
    betaIntegral (a + n) a' =
      betaIntegral a a' * Gamma (a + a') *
        (ascPochhammer ℂ n).eval a * (Gamma (a + a' + n))⁻¹ := by
  have han : 0 < (a + n).re := by simp only [add_re, natCast_re]; positivity
  have hc : 0 < (a + a').re := by simpa only [add_re] using add_pos ha ha'
  have hcn : 0 < (a + a' + n).re := by simp only [add_re, natCast_re]; positivity
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGc : Gamma (a + a') ≠ 0 := Gamma_ne_zero_of_re_pos hc
  have hGan : Gamma (a + n) ≠ 0 := Gamma_ne_zero_of_re_pos han
  have hGcn : Gamma (a + a' + n) ≠ 0 := Gamma_ne_zero_of_re_pos hcn
  have hpa : Gamma (a + n) = (ascPochhammer ℂ n).eval a * Gamma a := by
    have h := Gamma_add_nat_div_Gamma_eq (n := n) a (fun k hEq => by
      have := congrArg Complex.re hEq
      simp only [neg_re, natCast_re] at this
      linarith)
    exact (div_eq_iff hGa).mp h
  have hadd : a + n + a' = a + a' + n := by ring
  rw [betaIntegral_eq_Gamma_mul_div _ _ han ha',
    betaIntegral_eq_Gamma_mul_div _ _ ha ha', hpa, hadd]
  field_simp
private lemma hasSum_singleIntegral_kernel
    (b y : ι → ℂ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hy : ∀ i, ‖y i‖ < 1) :
    HasSum (fun n : ℕ =>
      carlsonRPolynomialNumerator n b y / (n.factorial : ℂ) * (u : ℂ) ^ n)
      (∏ i, (1 - (u : ℂ) * y i) ^ (-b i)) := by
  have hgen := hasSum_carlsonRPolynomialNumerator_div_factorial b y (u : ℂ)
    (fun i => by
      rw [norm_mul]
      simp only [norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu1) (hy i))
  convert hgen using 1
  unfold carlsonRGeneratingKernel
  apply Finset.prod_congr rfl
  intro i hi
  rw [Complex.cpow_neg]
  exact (one_div _).symm
private lemma hasSum_carlsonRUnitIntervalIntegral
    (a a' : ℂ) (b y : ι → ℂ) (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hy : ∀ i, ‖y i‖ < 1) :
    HasSum (fun n : ℕ =>
      carlsonRPolynomialNumerator n b y / (n.factorial : ℂ) *
        betaIntegral (a + n) a')
      (carlsonRUnitIntervalIntegral a a' b (fun i => 1 - y i)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  let K : ℝ → ℂ := fun u =>
    (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)
  let A : ℕ → ℂ := fun n =>
    carlsonRPolynomialNumerator n b y / (n.factorial : ℂ)
  let F : ℕ → ℝ → ℂ := fun n u => K u * (A n * (u : ℂ) ^ n)
  let f : ℝ → ℂ := fun u => K u * ∏ i, (1 - (u : ℂ) * y i) ^ (-b i)
  let M : ℕ → ℝ := fun n => ‖A n‖
  let B : ℕ → ℝ → ℝ := fun n u => M n * ‖K u‖
  have hAsum : Summable A := by
    simpa [A] using summable_carlsonRPolynomialNumerator_div_factorial b y 1
      (by simpa using hy)
  have hM : Summable M := by simpa [M] using hAsum.norm
  have hKint : Integrable K μ := by
    change IntegrableOn (fun u : ℝ =>
      (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)) (Set.Ioo 0 1) volume
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent ha ha')
  have hterm_point (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
      F n u = A n *
        ((u : ℂ) ^ (a + n - 1) * (1 - u : ℂ) ^ (a' - 1)) := by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    simp only [F, K]
    calc
      (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) * (A n * (u : ℂ) ^ n) =
          A n * (((u : ℂ) ^ (a - 1) * (u : ℂ) ^ n) *
            (1 - u : ℂ) ^ (a' - 1)) := by ring
      _ = A n * ((u : ℂ) ^ ((a - 1) + n) * (1 - u : ℂ) ^ (a' - 1)) := by
        rw [← Complex.cpow_natCast, Complex.cpow_add _ _ hu0]
      _ = A n * ((u : ℂ) ^ (a + n - 1) * (1 - u : ℂ) ^ (a' - 1)) := by
        congr 3
        ring
  have hFint (n : ℕ) : Integrable (F n) μ := by
    have han : 0 < (a + n).re := by simp only [add_re, natCast_re]; positivity
    have hbase : IntegrableOn (fun u : ℝ =>
        (u : ℂ) ^ (a + n - 1) * (1 - u : ℂ) ^ (a' - 1))
        (Set.Ioo 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (betaIntegral_convergent han ha')
    exact (hbase.const_mul (A n)).congr <| by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
      exact (hterm_point n hu).symm
  have hBsum : ∀ᵐ u ∂μ, Summable fun n => B n u := by
    filter_upwards with u
    exact hM.mul_right _
  have hBint : Integrable (fun u => ∑' n, B n u) μ := by
    have heq : (fun u => ∑' n, B n u) = fun u => (∑' n, M n) * ‖K u‖ := by
      funext u
      simp only [B]
      rw [tsum_mul_right]
    rw [heq]
    exact hKint.norm.const_mul _
  have hbound (n : ℕ) : ∀ᵐ u ∂μ, ‖F n u‖ ≤ B n u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    simp only [F, B, M, norm_mul]
    have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by
      simp only [norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      exact hu.2.le
    rw [norm_pow]
    calc
      ‖K u‖ * (‖A n‖ * ‖(u : ℂ)‖ ^ n) ≤ ‖K u‖ * (‖A n‖ * 1 ^ n) := by
        gcongr
      _ = ‖A n‖ * ‖K u‖ := by ring
  have hlim : ∀ᵐ u ∂μ, HasSum (fun n => F n u) (f u) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    exact (hasSum_singleIntegral_kernel b y hu.1.le hu.2.le hy).mul_left (K u)
  have hseries := hasSum_integral_of_dominated_convergence B
    (fun n => (hFint n).aestronglyMeasurable) hbound hBsum hBint hlim
  have hterm (n : ℕ) : ∫ u, F n u ∂μ = A n * betaIntegral (a + n) a' := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    exact hterm_point n hu
  have hfun : (fun n => ∫ u, F n u ∂μ) =
      fun n => A n * betaIntegral (a + n) a' := funext hterm
  rw [hfun] at hseries
  convert hseries using 1
  · rfl
  · unfold carlsonRUnitIntervalIntegral f K μ
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    ring
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i)
    (hb : b ∈ mvBetaConvergent)
    (hz : ∀ i, ‖1 - z i‖ < 1) :
    carlsonRUnitIntervalIntegral a a' b z =
      betaIntegral a a' * carlsonRIntegral (-a) b z := by
  let y : ι → ℂ := fun i => 1 - z i
  have hy : ∀ i, ‖y i‖ < 1 := hz
  have hzback : (fun i => 1 - y i) = z := by
    funext i
    simp [y]
  have hunit := hasSum_carlsonRUnitIntervalIntegral a a' b y ha ha' hy
  rw [hzback] at hunit
  have hr := (hasSum_regCarlsonRIntegral_near_one a b y hb hy).mul_left
    (betaIntegral a a' * Gamma (∑ i, b i))
  rw [hzback] at hr
  have hterms : (fun n : ℕ =>
      carlsonRPolynomialNumerator n b y / (n.factorial : ℂ) *
        betaIntegral (a + n) a') =
      fun n => (betaIntegral a a' * Gamma (∑ i, b i)) *
        ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * regCarlsonR n y b) := by
    funext n
    change carlsonRPolynomialNumerator n b y / (n.factorial : ℂ) *
        betaIntegral (a + n) a' =
      (betaIntegral a a' * Gamma (∑ i, b i)) *
        ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ) *
          regCarlsonRPolynomial n b y)
    rw [regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma]
    rw [← hsum]
    rw [betaIntegral_add_nat_left a a' n ha ha']
    ring
  rw [hterms] at hunit
  exact hunit.unique (by
    simpa [carlsonRIntegral, mul_assoc] using hr)
end DirichletTransform
