-- Prove2me | solution 1 for DirichletTransform.carlsonRPositiveRayIntegral_eq_unitInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:23:04.299734+00:00
-- url     : https://prove2.me/submissions/8c351d55-ba3a-47d5-9395-999e112ef868

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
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


section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma image_recip_add_one_Ioi :
    (fun s : ℝ => (s + 1)⁻¹) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 0 < s at hs
    constructor
    · exact inv_pos.mpr (by linarith)
    · rw [inv_lt_one₀ (by linarith : 0 < s + 1)]
      linarith
  · intro hu
    refine ⟨u⁻¹ - 1, ?_, ?_⟩
    · change 0 < u⁻¹ - 1
      rw [sub_pos]
      exact (one_lt_inv₀ hu.1).2 hu.2
    · have hu0 : u ≠ 0 := hu.1.ne'
      field_simp
      ring
private lemma injOn_recip_add_one :
    Set.InjOn (fun s : ℝ => (s + 1)⁻¹) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hx0 : x + 1 ≠ 0 := by linarith
  have hy0 : y + 1 ≠ 0 := by linarith
  exact add_right_cancel (inv_injective hxy)
private lemma hasDerivAt_recip_add_one (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => (x + 1)⁻¹) (-((s + 1) ^ 2)⁻¹) s := by
  have hs0 : s + 1 ≠ 0 := by linarith
  convert! ((hasDerivAt_id s).add_const 1 |>.inv hs0) using 1
  all_goals simp only [id_eq]
  all_goals ring
private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {x e : ℂ} (hx : x ≠ 0) :
    ((r : ℂ) * x) ^ e = (r : ℂ) ^ e * x ^ e := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hx),
    Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hx,
    Complex.log_ofReal_mul hr hx, ofReal_log hr.le, add_mul, Complex.exp_add]
omit [Fintype ι] in
/-- A finite product of complex powers with the same nonzero base combines by adding the
exponents. -/
private lemma prod_cpow_same_base
    (s : Finset ι) (r : ℂ) (hr : r ≠ 0) (e : ι → ℂ) :
    ∏ i ∈ s, r ^ e i = r ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← Complex.cpow_add _ _ hr]
set_option maxHeartbeats 800000 in
/-- Pointwise form of the reciprocal-translation substitution relating Carlson's ray and
unit-interval integrands. -/
private lemma ray_substitution_point
    {a a' : ℂ} {b z : ι → ℂ}
    (hsum : a + a' = ∑ i, b i) (hz : z ∈ carlsonRVariableDomain)
    {s : ℝ} (hs : s ∈ Set.Ioi 0) :
    |-((s + 1) ^ 2)⁻¹| •
        (((((s + 1)⁻¹ : ℝ) : ℂ) ^ (a' - 1) *
          (1 - (((s + 1)⁻¹ : ℝ) : ℂ)) ^ (a - 1)) *
          ∏ i, ((1 - (((s + 1)⁻¹ : ℝ) : ℂ)) +
            (((s + 1)⁻¹ : ℝ) : ℂ) * z i) ^ (-b i)) =
      (s : ℂ) ^ (a - 1) * ∏ i, (z i + (s : ℂ)) ^ (-b i) := by
  change 0 < s at hs
  let d : ℝ := s + 1
  let r : ℝ := d⁻¹
  have hd : 0 < d := by dsimp [d]; linarith
  have hr : 0 < r := inv_pos.mpr hd
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have habs : |-((s + 1) ^ 2)⁻¹| = r ^ 2 := by
    dsimp [r, d]
    rw [abs_neg, abs_inv, abs_pow, abs_of_pos (by linarith : 0 < s + 1), inv_pow]
  have hone : (1 : ℂ) - (r : ℂ) = (r : ℂ) * (s : ℂ) := by
    have hreal : 1 - r = r * s := by
      dsimp [r, d]
      field_simp
      ring
    exact_mod_cast hreal
  have hq (i : ι) : (1 : ℂ) - (r : ℂ) + (r : ℂ) * z i =
      (r : ℂ) * (z i + (s : ℂ)) := by
    rw [hone]
    ring
  have hzi (i : ι) : z i + (s : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, zero_re] at hre
    have := hz i
    dsimp only [carlsonRightHalfPlane, Set.mem_ofPred_eq] at this
    linarith
  have hprod :
      (∏ i, ((r : ℂ) * (z i + (s : ℂ))) ^ (-b i)) =
        (r : ℂ) ^ (∑ i, -b i) * ∏ i, (z i + (s : ℂ)) ^ (-b i) := by
    simp_rw [ofReal_mul_cpow hr (hzi _)]
    rw [Finset.prod_mul_distrib, prod_cpow_same_base Finset.univ (r : ℂ) hr0]
  have hexp : (2 : ℂ) + (a' - 1) + (a - 1) + ∑ i, -b i = 0 := by
    rw [Finset.sum_neg_distrib, ← hsum]
    ring
  have hrpow : (r : ℂ) ^ (2 : ℕ) * (r : ℂ) ^ (a' - 1) *
      (r : ℂ) ^ (a - 1) * (r : ℂ) ^ (∑ i, -b i) = 1 := by
    rw [← Complex.cpow_natCast]
    rw [← Complex.cpow_add _ _ hr0, ← Complex.cpow_add _ _ hr0,
      ← Complex.cpow_add _ _ hr0]
    have hexp' : ((2 : ℕ) : ℂ) + (a' - 1) + (a - 1) + ∑ i, -b i = 0 := by
      simpa only [Nat.cast_ofNat] using hexp
    rw [hexp', Complex.cpow_zero]
  rw [habs]
  change (r ^ 2 : ℝ) • _ = _
  rw [Complex.real_smul]
  rw [show ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ (2 : ℕ) by norm_cast]
  change (r : ℂ) ^ (2 : ℕ) *
      (((r : ℂ) ^ (a' - 1) * ((1 : ℂ) - (r : ℂ)) ^ (a - 1)) *
        ∏ i, ((1 : ℂ) - (r : ℂ) + (r : ℂ) * z i) ^ (-b i)) = _
  rw [show
      (fun i => ((1 : ℂ) - (r : ℂ) + (r : ℂ) * z i) ^ (-b i)) =
        fun i => ((r : ℂ) * (z i + (s : ℂ))) ^ (-b i) by
          funext i
          rw [hq i], hprod, hone, Complex.mul_cpow_ofReal_nonneg hr.le hs.le]
  calc
    (r : ℂ) ^ (2 : ℕ) *
        (((r : ℂ) ^ (a' - 1) *
          ((r : ℂ) ^ (a - 1) * (s : ℂ) ^ (a - 1))) *
          ((r : ℂ) ^ (∑ i, -b i) * ∏ i, (z i + (s : ℂ)) ^ (-b i))) =
        ((r : ℂ) ^ (2 : ℕ) * (r : ℂ) ^ (a' - 1) *
          (r : ℂ) ^ (a - 1) * (r : ℂ) ^ (∑ i, -b i)) *
          ((s : ℂ) ^ (a - 1) * ∏ i, (z i + (s : ℂ)) ^ (-b i)) := by ring
    _ = _ := by rw [hrpow, one_mul]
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
    (hsum : a + a' = ∑ i, b i) (hz : z ∈ carlsonRVariableDomain) :
    carlsonRPositiveRayIntegral a b z = carlsonRUnitIntervalIntegral a' a b z := by
  let φ : ℝ → ℝ := fun s => (s + 1)⁻¹
  let φ' : ℝ → ℝ := fun s => -((s + 1) ^ 2)⁻¹
  let g : ℝ → ℂ := fun u =>
    ((u : ℂ) ^ (a' - 1) * (1 - u : ℂ) ^ (a - 1)) *
      ∏ i, ((1 - u : ℂ) + (u : ℂ) * z i) ^ (-b i)
  have hchange := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi
    (fun s hs => (hasDerivAt_recip_add_one s hs).hasDerivWithinAt)
    injOn_recip_add_one g
  rw [show φ '' Set.Ioi 0 = Set.Ioo 0 1 by
      simpa [φ] using image_recip_add_one_Ioi] at hchange
  have hright : (∫ s : ℝ in Set.Ioi 0, |φ' s| • g (φ s)) =
      carlsonRPositiveRayIntegral a b z := by
    unfold carlsonRPositiveRayIntegral
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simpa [φ, φ', g] using ray_substitution_point hsum hz hs
  rw [hright] at hchange
  exact hchange.symm.trans <| by
    unfold carlsonRUnitIntervalIntegral
    simp [g]
end DirichletTransform
