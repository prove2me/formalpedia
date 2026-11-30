-- Prove2me | solution 1 for PositivityTheory.Xgp.W.exists_hasVal_of_regAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:51:05.692132+00:00
-- url     : https://prove2.me/submissions/bf5ce9a6-0d8f-4fb9-bc77-5fa08e7a77a9

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L}
namespace PositivityTheory.Xgp.W
theorem _root_.solution {s : Φ} (hs : RegAt y (mCoordIdeal z) s) : ∃ v, HasVal y z s v := by
  obtain ⟨d, g, h, hg, hh, hn, e⟩ := hs
  have h0 : aeval z h ≠ 0 := fun e => hn ((mem_iff_of_homog hh).2 e)
  exact ⟨aeval z g / aeval z h, d, g, h, hg, hh, h0, e, (div_mul_cancel₀ _ h0).symm⟩
end PositivityTheory.Xgp.W
