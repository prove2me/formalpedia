-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualGOUPositiveDomainAtReachableStatesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:50:35.953926+00:00
-- url     : https://prove2.me/submissions/08bbbc92-4bdc-414e-8b9d-27e1952da99b

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_37.hex_bd.Thm_Kyprianou_Ch08_StageB_actualSourceGouGrowthV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_8e.hex_72.Thm_Kyprianou_Ch08_StageB_source_gou_log_jumps_give_local_psi_quotient
import Theorems.hex_fc.hex_a6.Thm_Kyprianou_Ch08_StageB_exponentPrimitiveEventuallyAffineLowerV1
import Theorems.hex_99.hex_c5.Thm_Kyprianou_Ch08_StageB_mellinHIntegrableOfAffineExponentV1
import Theorems.hex_32.hex_cb.Thm_Kyprianou_Ch08_StageB_gouHStrictlyPositiveOnDomainV1
import Theorems.hex_94.hex_20.Thm_Kyprianou_Ch08_StageB_actualGouBVReachableUpperBoundV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (a y : ℝ) (ha : 0 < a) (hy : y ≤ a)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (hCase : ¬ HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∨
      (HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∧
        M.meanReversion*a < bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure))
    (q : ℝ) (hq : 0 < q) :
    let ψ := tripletLaplace (-M.driver.triplet.drift) M.driver.gaussianCoefficient M.driver.triplet.levyMeasure
    let r := M.meanReversion
    IsGOUPositiveHDomain ψ r q y a ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ∃ b > GOUPath M y t w, HIsIntegrable ψ r (q/r) b) := by
  intro ψ r
  let D := M.driver
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  have hr : 0 < r := M.positiveMeanReversion
  have hν : 0 < q/r := div_pos hq hr
  have hψ : IsLaplaceExponent (D.toData P) ψ := by
    intro β t hβ ht
    obtain ⟨hi,he⟩ := source_result81_law_positive_mgf Ω P D t β hβ
    refine ⟨hi,?_⟩
    change ψ β = Real.log (∫ w, Real.exp (β*D.X t w) ∂P)/(t : ℝ)
    rw [he,Real.log_exp]
    change ψ β = ((t : ℝ)*ψ β)/(t : ℝ)
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht.ne']
  have hLoc (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable (fun v => ψ v/v) volume 0 x := by
    rcases hx.eq_or_lt with he | hp
    · subst x
      exact IntervalIntegrable.refl
    · exact source_gou_log_jumps_give_local_psi_quotient Ω P D ψ hψ hLog x hp
  have makeH (z B : ℝ) (hB : 0 < B) (hzB : r*z < B)
      (hSlope : ∀ᶠ θ : ℝ in atTop, B < ψ θ/θ) : HIsIntegrable ψ r (q/r) z := by
    obtain ⟨T,hT⟩ := eventually_atTop.mp hSlope
    have hThreshold : ∃ T > 0, ∀ u ≥ T, r*(B/r) ≤ ψ u/u := by
      refine ⟨max T 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
      intro u hu
      rw [mul_div_cancel₀ _ hr.ne']
      exact (hT u ((le_max_left _ _).trans hu)).le
    obtain ⟨hCont,hAff⟩ := exponentPrimitiveEventuallyAffineLowerV1
      (fun v => ψ v/v) r (B/r) hr hLoc hThreshold
    exact ⟨hr,hν,mellinHIntegrableOfAffineExponentV1
      (fun u => (1/r)*(∫ v in (0 : ℝ)..u, ψ v/v)) z (B/r) (q/r) (by
      apply (lt_div_iff₀ hr).mpr
      simpa [mul_comm] using hzB) hν hCont hAff⟩
  have hh (z : ℝ) (hz : ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∨
        r*z < d) : HIsIntegrable ψ r (q/r) z := by
    by_cases hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure
    · have hda : r*a < d := hCase.elim (fun h => (h hBV).elim) (fun h => h.2)
      have hd : 0 < d := (mul_pos hr ha).trans hda
      have hdz : r*z < d := hz.resolve_left (not_not.mpr hBV)
      obtain ⟨B,hLo,hHi⟩ := exists_between (max_lt_iff.mpr ⟨hd,hdz⟩)
      apply makeH z B ((le_max_left _ _).trans_lt hLo) ((le_max_right _ _).trans_lt hLo)
      exact actualSourceGouGrowthV1 Ω P D B ((le_max_left _ _).trans_lt hLo) (Or.inr ⟨hBV,hHi⟩)
    · let B := max 0 (r*z)+1
      have hB : 0 < B := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
      have hzB : r*z < B := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
      exact makeH z B hB hzB (actualSourceGouGrowthV1 Ω P D B hB (Or.inl hBV))
  have hA : HIsIntegrable ψ r (q/r) a := hh a (hCase.imp id And.right)
  have hY : HIsIntegrable ψ r (q/r) y := hh y (hCase.imp id (fun h => (mul_le_mul_of_nonneg_left hy hr.le).trans_lt h.2))
  refine ⟨⟨hr,hq,hY,hA,(gouHStrictlyPositiveOnDomainV1 ψ r (q/r) a hA).ne'⟩, ?_⟩
  rcases hCase with hU | ⟨hBV,hB⟩
  · exact Eventually.of_forall fun w t => ⟨GOUPath M y t w+1,lt_add_of_pos_right _ zero_lt_one,hh _ (Or.inl hU)⟩
  · have hrY : r*y < d := (mul_le_mul_of_nonneg_left hy hr.le).trans_lt hB
    filter_upwards [actualGouBVReachableUpperBoundV1 Ω P M y hBV hrY] with w hw
    intro t
    obtain ⟨b,hb,hBd⟩ := exists_between (hw t)
    exact ⟨b,hb,hh b (Or.inr (by simpa [mul_comm] using (lt_div_iff₀ hr).mp hBd))⟩
