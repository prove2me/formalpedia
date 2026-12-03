-- Prove2me | solution 1 for PositivityTheory.Xgp.W.elem_lowerUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:04:29.525002+00:00
-- url     : https://prove2.me/submissions/08fb079a-078d-430b-a4da-d0ddeff9c232

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_ef.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutation
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_d5.hex_72.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
import Theorems.hex_b5.hex_aa.Thm_PositivityTheory_Xgp_W_elem_apply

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
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg3
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {R : Type} [CommRing R] {N j : ℕ}
variable {a b ca cb : Fin N}
namespace PositivityTheory.Xgp.W
theorem _root_.solution (hcb : (cb : ℕ) = ca + 1) (t : R) : IsLowerUni (1 + Matrix.single cb ca t) := by
  refine ⟨fun r => ?_, fun r c h => ?_⟩
  · rw [elem_apply, if_pos rfl, if_neg, add_zero]
    rintro ⟨rfl, h⟩
    rw [h] at hcb; omega
  · rw [elem_apply, if_neg h.ne, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩
    rw [Fin.lt_def] at h; omega
end PositivityTheory.Xgp.W
