-- Prove2me | Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
-- name    : Carlson_TwoVariable_EqualParameter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:38:21.694067+00:00
-- url     : https://prove2.me/theorems/531cf7bf-1df3-5755-8096-84baf0da62f6
-- title:
--   Equal Parameter
-- statement:
--   Definitions and structural lemmas for Equal Parameter, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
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
public import Theorems.hex_82.hex_ea.Thm_DirichletTransform_TwoVariable_Gamma_mul_quadraticGammaRatio
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_21.hex_f5.Thm_DirichletTransform_TwoVariable_regRContinued_secondQuadratic
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_c8.hex_68.Thm_DirichletTransform_analyticAt_regCarlsonRContinued_comp
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral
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
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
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
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
def IsRegEqualRContinuation (t x y : ℂ) (G : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ G univ ∧ ∀ β, 0 < β.re →
    G β = rIntegral t β β x y / Gamma (β + 1 / 2)
theorem isRegEqualRContinuation_of_quadratic
    (t s x y : ℂ) (Z : Fin 2 → ℂ) (hZ : Z ∈ carlsonRVariableDomain)
    (hz : pair x y ∈ carlsonRVariableDomain) (b : ℂ → Fin 2 → ℂ)
    (hb : AnalyticOnNhd ℂ b univ)
    (h : ∀ β, regCarlsonRContinued t (pair x y) hz (pair β β) =
      quadraticGammaRatio β * regCarlsonRContinued s Z hZ (b β)) :
    IsRegEqualRContinuation t x y (fun β => regCarlsonRContinued s Z hZ (b β)) := by
  refine ⟨fun β _ => analyticAt_regCarlsonRContinued_comp hZ analyticAt_const (hb β trivial), ?_⟩
  intro β hβ
  have hpos : pair β β ∈ mvBetaConvergent := by intro i; fin_cases i <;> exact hβ
  have hc : 0 < (β + 1 / 2).re := by simp only [add_re]; norm_num; linarith
  apply (eq_div_iff (Gamma_ne_zero_of_re_pos hc)).mpr
  have H := h β
  rw [regCarlsonRContinued_eq_integral _ hz hpos] at H
  change _ = Gamma (∑ i, pair β β i) * regCarlsonRIntegral t (pair β β) (pair x y)
  rw [sum_pair, H, ← mul_assoc, Gamma_mul_quadraticGammaRatio hβ, mul_comm]
theorem isRegEqualRContinuation_secondQuadratic (t x y : ℂ) (hz : SecondQuadraticDomain x y) :
    IsRegEqualRContinuation t (x ^ 2) (y ^ 2) (fun β => regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (2 * β + t) (1 / 2 - β - t))) := by
  apply isRegEqualRContinuation_of_quadratic t t (x ^ 2) (y ^ 2) _ hz.2 hz.1
  · intro β _
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
    · exact (analyticAt_const.sub analyticAt_id).sub analyticAt_const
  · exact fun β => regRContinued_secondQuadratic t β x y hz
lemma exists_right_root {z : ℂ} (hz : 0 < z.re) :
    ∃ x : ℂ, x ^ 2 = z ∧ 0 < x.re ∧ |x.im| < x.re := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < (2 : ℕ) by omega)
  have hs : u.im ^ 2 < u.re ^ 2 := by
    have H := congrArg Complex.re hu
    simp only [pow_two, mul_re] at H
    nlinarith
  have hn : u.re ≠ 0 := by intro h; rw [h] at hs; nlinarith [sq_nonneg u.im]
  have hp : ∀ v : ℂ, v ^ 2 = z → 0 < v.re → |v.im| < v.re := by
    intro v hv hvp
    have H := congrArg Complex.re hv
    simp only [pow_two, mul_re] at H
    exact (sq_lt_sq₀ (abs_nonneg _) hvp.le).mp (by rw [sq_abs]; nlinarith)
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-u, by simpa using hu, by simpa using neg_pos.mpr h, ?_⟩
    exact hp (-u) (by simpa using hu) (by simpa using neg_pos.mpr h)
  · exact ⟨u, hu, h, hp u hu h⟩
lemma secondQuadraticDomain_of_right_roots {x y : ℂ}
    (hx : |x.im| < x.re) (hy : |y.im| < y.re) : SecondQuadraticDomain x y := by
  have hxpos : 0 < x.re := (abs_nonneg _).trans_lt hx
  have hypos : 0 < y.re := (abs_nonneg _).trans_lt hy
  have hx₂ : x.im ^ 2 < x.re ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hxpos.le).mpr hx
  have hy₂ : y.im ^ 2 < y.re ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hypos.le).mpr hy
  have hprod : x.im * y.im < x.re * y.re :=
    (le_abs_self _).trans_lt (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hy hxpos))
  have hsum : (x.im + y.im) ^ 2 < (x.re + y.re) ^ 2 := by
    have h : |x.im + y.im| < x.re + y.re := (abs_add_le _ _).trans_lt (add_lt_add hx hy)
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) (add_pos hxpos hypos).le).mpr h
  constructor
  · intro i; fin_cases i
    · change 0 < (x ^ 2).re
      simp only [pow_two, mul_re]; nlinarith
    · change 0 < (y ^ 2).re
      simp only [pow_two, mul_re]; nlinarith
  · intro i; fin_cases i
    · change 0 < (arithmeticMeanSq x y).re
      norm_num [arithmeticMeanSq, pow_two, mul_re, mul_im, div_re, div_im]
      nlinarith
    · change 0 < (x * y).re
      rw [mul_re]; linarith
theorem exists_isRegEqualRContinuation (t x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) :
    ∃ G, IsRegEqualRContinuation t x y G := by
  obtain ⟨u, hu, _, hup⟩ := exists_right_root (show 0 < x.re from hz 0)
  obtain ⟨v, hv, _, hvp⟩ := exists_right_root (show 0 < y.re from hz 1)
  exact ⟨_, by simpa only [hu, hv] using
    isRegEqualRContinuation_secondQuadratic t u v (secondQuadraticDomain_of_right_roots hup hvp)⟩
def regEqualRContinued (t x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) : ℂ → ℂ :=
  (exists_isRegEqualRContinuation t x y hz).choose
def equalRContinued (t x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) (β : ℂ) : ℂ :=
  Gamma (β + 1 / 2) * regEqualRContinued t x y hz β
end DirichletTransform.TwoVariable
end


