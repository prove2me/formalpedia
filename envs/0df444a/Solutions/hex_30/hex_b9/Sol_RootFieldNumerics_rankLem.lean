-- Prove2me | solution 1 for RootFieldNumerics.rankLem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:55:58.683457+00:00
-- url     : https://prove2.me/submissions/c4a2e7dd-b1de-4529-a42e-f1930c9ad2a1

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_61.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MvPolynomialEqZeroOfEventually
import Definitions.hex_0c.hex_42.Def_Development_WeilBound_CoreStatements_FlagImmersions_RankLem
import Theorems.hex_5e.hex_c9.Thm_GlobalTheory_CountableFibres_exists_injective_fderiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open RootFieldNumerics
namespace RootFieldNumerics
theorem _root_.solution : RankLem := fun _ _ _ _ hV hne hΦ hc =>
  GlobalTheory.CountableFibres.exists_injective_fderiv hV hne (fun z hz => (hΦ z hz).contDiffAt) hc
end RootFieldNumerics
