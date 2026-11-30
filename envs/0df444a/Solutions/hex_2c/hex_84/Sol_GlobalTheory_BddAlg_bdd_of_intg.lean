-- Prove2me | solution 1 for GlobalTheory.BddAlg.bdd_of_intg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:55:07.786119+00:00
-- url     : https://prove2.me/submissions/680b808d-f7b5-4c39-8d04-173880887bfb

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
omit [IsUltrametricDist K]
namespace GlobalTheory.BddAlg
theorem _root_.solution {S : MvPowerSeries σ K} (h : Intg S) : Bdd S := ⟨1, h⟩
end GlobalTheory.BddAlg
