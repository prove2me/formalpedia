-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Exhaustion.tsum_exhaust_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:28:52.275712+00:00
-- url     : https://prove2.me/submissions/62b05a09-8c7b-42c6-8a13-779fa2c7a866

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_dd.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumExhaustionUnramified
import Theorems.hex_56.hex_4a.Thm_GlobalTheory_CompanionTheory_Exhaustion_summable_norm_of_exhaustion
import Theorems.hex_2a.hex_b1.Thm_GlobalTheory_CompanionTheory_Exhaustion_tsum_exhaust

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Exhaustion
open Filter Topology
variable {α E : Type*} [NormedAddCommGroup E]
namespace GlobalTheory.CompanionTheory.Exhaustion
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.TsumExhaust := by
  intro α f C hC hex ⟨K, hK⟩
  exact ⟨summable_norm_of_exhaustion hC hex hK, (tsum_exhaust hC hex hK).2⟩
end GlobalTheory.CompanionTheory.Exhaustion
