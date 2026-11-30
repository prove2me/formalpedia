-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regRContinued_secondQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:19.350802+00:00
-- url     : https://prove2.me/submissions/95b185d3-119d-4d7c-ba7a-bb6b91dcbce2

module
public import Definitions.hex_7a.hex_a6.Def_Carlson_TwoVariable_Quadratic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Theorems.hex_54.hex_4b.Thm_DirichletTransform_TwoVariable_analyticOnNhd_quadraticGammaRatio
public import Theorems.hex_82.hex_ea.Thm_DirichletTransform_TwoVariable_Gamma_mul_quadraticGammaRatio
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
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
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_15.hex_c1.Thm_DirichletTransform_TwoVariable_rIntegral_secondQuadratic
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


section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private lemma analyticAt_coordinate (p : Fin 2 → ℂ) (i : Fin 2) :
    AnalyticAt ℂ (fun q : Fin 2 → ℂ => q i) p :=
  (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt p
private theorem quadratic_parameter_identity
    (l : ℂ → ℂ) (r : ℂ → ℂ → Fin 2 → ℂ)
    (hl : AnalyticOnNhd ℂ l univ)
    (hr : AnalyticOnNhd ℂ (fun p : Fin 2 → ℂ => r (p 0) (p 1)) univ)
    (hseed : r 0 (1 / 4) ∈ mvBetaConvergent)
    (hsum : ∀ t β, ∑ i, r t β i = β + 1 / 2)
    (z Z : Fin 2 → ℂ) (hz : z ∈ carlsonRVariableDomain) (hZ : Z ∈ carlsonRVariableDomain)
    (hnative : ∀ t β, pair β β ∈ mvBetaConvergent → r t β ∈ mvBetaConvergent →
      carlsonRIntegral (l t) (pair β β) z = carlsonRIntegral t (r t β) Z)
    (t β : ℂ) :
    regCarlsonRContinued (l t) z hz (pair β β) =
      quadraticGammaRatio β * regCarlsonRContinued t Z hZ (r t β) := by
  let L : (Fin 2 → ℂ) → ℂ := fun p => regCarlsonRContinued (l (p 0)) z hz (pair (p 1) (p 1))
  let R : (Fin 2 → ℂ) → ℂ := fun p => quadraticGammaRatio (p 1) *
    regCarlsonRContinued (p 0) Z hZ (r (p 0) (p 1))
  have hleft : AnalyticOnNhd ℂ L univ := by
    intro p _
    apply analyticAt_regCarlsonRContinued_comp hz
    · exact (hl _ (mem_univ _)).comp (analyticAt_coordinate p 0)
    · apply analyticAt_pi_iff.mpr
      intro i; fin_cases i <;> exact (analyticAt_coordinate p 1)
  have hright : AnalyticOnNhd ℂ R univ := by
    intro p _
    apply AnalyticAt.mul
    · exact (analyticOnNhd_quadraticGammaRatio _ (mem_univ _)).comp
        (analyticAt_coordinate p 1)
    · exact analyticAt_regCarlsonRContinued_comp hZ
        (analyticAt_coordinate p 0) (hr p (mem_univ _))
  let o := pair (0 : ℂ) (1 / 4)
  have hbc : ContinuousAt (fun p : Fin 2 → ℂ => pair (p 1) (p 1)) o := by
    apply continuousAt_pi.mpr
    intro i; fin_cases i <;> exact (continuous_apply 1).continuousAt
  have hbl := hbc.tendsto.eventually (isOpen_mvBetaConvergent.mem_nhds (by
    intro i; fin_cases i <;> norm_num [o, pair]))
  have hbr := (hr o (mem_univ _)).continuousAt.tendsto.eventually
    (isOpen_mvBetaConvergent.mem_nhds hseed)
  have hevent : L =ᶠ[𝓝 o] R := by
    filter_upwards [hbl, hbr] with p hbp hrp
    dsimp [L, R]
    rw [regCarlsonRContinued_eq_integral _ hz hbp, regCarlsonRContinued_eq_integral _ hZ hrp]
    have hβ : 0 < (p 1).re := hbp 0
    have htotal : 0 < (p 1 + p 1).re := by simpa using add_pos hβ hβ
    apply mul_left_cancel₀ (Gamma_ne_zero_of_re_pos htotal)
    rw [← mul_assoc, Gamma_mul_quadraticGammaRatio hβ]
    have H := hnative (p 0) (p 1) hbp hrp
    simpa only [carlsonRIntegral, sum_pair, hsum] using H
  exact congrFun (hleft.eq_of_eventuallyEq hright hevent) (pair t β)
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ) (hz : SecondQuadraticDomain x y) :
    regCarlsonRContinued t (pair (x ^ 2) (y ^ 2)) hz.1 (pair β β) =
      quadraticGammaRatio β * regCarlsonRContinued t
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
        (pair (2 * β + t) (1 / 2 - β - t)) := by
  apply quadratic_parameter_identity id (fun t β => pair (2 * β + t) (1 / 2 - β - t))
  · exact analyticOnNhd_id
  · intro p _
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact (analyticAt_const.mul (analyticAt_coordinate p 1)).add
        (analyticAt_coordinate p 0)
    · exact (analyticAt_const.sub (analyticAt_coordinate p 1)).sub
        (analyticAt_coordinate p 0)
  · intro i; fin_cases i <;> norm_num [pair]
  · intro t β; simp only [sum_pair]; ring
  · exact fun t β hb hr => rIntegral_secondQuadratic t β x y hb hr hz
end DirichletTransform.TwoVariable
