-- Prove2me | solution 1 for PositivityTheory.Xgp.W.HasVal.mem_ratioField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:08:38.282219+00:00
-- url     : https://prove2.me/submissions/d2bb2229-c78f-4cd3-9aa6-9888ab412c95

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Theorems.hex_d0.hex_1c.Thm_PositivityTheory_Xgp_W_aeval_ratioPt
import Theorems.hex_cb.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_coe_aeval_ratioPtL_ffa96add92ff
import Theorems.hex_1f.hex_03.Thm_PositivityTheory_Xgp_W_IsPt_aeval_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg2
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable (y : (Σ k, ι k) → Φ) (k₀ : K) (A B : ι k₀ → Φ)
variable {y k₀ B}
open CoordinateConeArithVar
namespace PositivityTheory.Xgp.W
namespace HasVal
theorem _root_.solution [CharZero Φ] {z : (Σ k, ι k) → L} (hz : IsPt y z) {c : ∀ k, ι k}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {s : Φ} {v : L} (h : HasVal y z s v) : s ∈ ratioField y c := by
  obtain ⟨d, g, h, hg, hh, h0, e, -⟩ := h
  have h1 := hz.aeval_ne hh h0
  have hp : (∏ k, (y ⟨k, c k⟩)⁻¹ ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (inv_ne_zero (hc k))
  have : s = aeval (ratioPt y c) g / aeval (ratioPt y c) h := by
    rw [aeval_ratioPt hg, aeval_ratioPt hh, e, mul_div_mul_left _ _ hp, mul_div_cancel_right₀ _ h1]
  rw [this, ← coe_aeval_ratioPtL, ← coe_aeval_ratioPtL]
  exact div_mem (Subtype.property _) (Subtype.property _)
end HasVal
end PositivityTheory.Xgp.W
