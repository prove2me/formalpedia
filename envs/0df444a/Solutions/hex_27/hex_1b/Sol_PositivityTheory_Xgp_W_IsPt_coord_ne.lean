-- Prove2me | solution 1 for PositivityTheory.Xgp.W.IsPt.coord_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:56:36.171661+00:00
-- url     : https://prove2.me/submissions/395f1ebe-458a-4acf-856d-647a47130fa5

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_1f.hex_03.Thm_PositivityTheory_Xgp_W_IsPt_aeval_ne
import Theorems.hex_91.hex_e8.Thm_PositivityTheory_Xgp_W_isMultiHomog_X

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
namespace PositivityTheory.Xgp.W
namespace IsPt
theorem _root_.solution {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L} (hz : IsPt y z) {q : Σ k, ι k} (h : z q ≠ 0) :
    y q ≠ 0 := by
  have := hz.aeval_ne (isMultiHomog_X q) (by rwa [aeval_X])
  rwa [aeval_X] at this
end IsPt
end PositivityTheory.Xgp.W
