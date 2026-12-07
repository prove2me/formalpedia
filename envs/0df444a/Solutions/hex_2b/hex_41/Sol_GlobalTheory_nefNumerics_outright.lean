-- Prove2me | solution 1 for GlobalTheory.nefNumerics_outright
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:47:19.175214+00:00
-- url     : https://prove2.me/submissions/c766840b-19c7-4d7e-bbc9-3e8d3c066958

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefNumericsOfRiemannRoch
import Definitions.hex_5b.hex_34.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_NefProductNonnegStatement
import Definitions.hex_7e.hex_7b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_NefRiemannRochStatement
import Definitions.hex_01.hex_c6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_NefLineBundleNumericalTheoremsProof
import Theorems.hex_f7.hex_05.Thm_GlobalTheory_Published_nefNumerics_of_product_of_riemannRoch
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_T_nef_product_nonneg
import Theorems.hex_bd.hex_8a.Thm_GlobalTheory_T_nef_riemann_roch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.NefNumerics :=
  GlobalTheory.Published.nefNumerics_of_product_of_riemannRoch GlobalTheory.T.nef_product_nonneg GlobalTheory.T.nef_riemann_roch
end GlobalTheory
