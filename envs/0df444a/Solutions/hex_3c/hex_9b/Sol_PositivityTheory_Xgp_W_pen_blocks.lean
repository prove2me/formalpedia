-- Prove2me | solution 1 for PositivityTheory.Xgp.W.pen_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:02:50.78621+00:00
-- url     : https://prove2.me/submissions/e585da01-93bd-4c7b-9155-41af1fdedfbe

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Theorems.hex_f0.hex_4e.Thm_PositivityTheory_Xgp_W_sum_smul_penCo_none_eq_one
import Theorems.hex_df.hex_05.Thm_PositivityTheory_Xgp_W_exists_ne_of_sum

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
theorem _root_.solution (h0 : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {α : ι k₀ → Φ} (hA : ∑ m, α m * A m = 1)
    (hB : ∑ m, α m * B m = 0) (t : RatFunc Φ) : ∀ o, ∃ i, penCo y k₀ A B t ⟨o, i⟩ ≠ 0 := by
  rintro (_ | k)
  · exact exists_ne_of_sum ((sum_smul_penCo_none_eq_one (y := y) A hA hB t).trans_ne one_ne_zero)
  · obtain ⟨i, hi⟩ := h0 k
    exact ⟨i, (map_ne_zero _).2 hi⟩
end PositivityTheory.Xgp.W
