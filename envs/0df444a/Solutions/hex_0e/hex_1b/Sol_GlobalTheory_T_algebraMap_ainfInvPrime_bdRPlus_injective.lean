-- Prove2me | solution 1 for GlobalTheory.T.algebraMap_ainfInvPrime_bdRPlus_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:12:09.080798+00:00
-- url     : https://prove2.me/submissions/ad47792d-9ef3-4ca7-8e89-4ea4e71f0ac3

import Mathlib
import Definitions.hex_c3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapAinfInvPrimeBdRPlusInjective
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_17.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapAinfInvPrimeBdRPlusInjectiveStatement
import Theorems.hex_0e.hex_a6.Thm_GlobalTheory_MemLoc_algebraMap_AinfP_BdRp_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], Function.Injective (algebraMap (Per.AinfP l) (Per.BdRp l)) := by
  first | exact @GlobalTheory.MemLoc.algebraMap_AinfP_BdRp_injective | exact GlobalTheory.MemLoc.algebraMap_AinfP_BdRp_injective | (intros; apply GlobalTheory.MemLoc.algebraMap_AinfP_BdRp_injective <;> assumption)
end _root_.GlobalTheory.T
