-- Prove2me | solution 1 for GlobalTheory.T.acrisToBdRPlus_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:42:09.384772+00:00
-- url     : https://prove2.me/submissions/33a1b69d-7f5f-4a6b-90f9-0fa338aead19

import Mathlib
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Theorems.hex_79.hex_ac.Thm_GlobalTheory_MemLoc_crisP_injective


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ j : Per.Acris l →+* Per.BdRp l, IsCrisP j → Function.Injective j := by
  first | exact @GlobalTheory.MemLoc.crisP_injective | exact GlobalTheory.MemLoc.crisP_injective | (intros; apply GlobalTheory.MemLoc.crisP_injective <;> assumption)
end _root_.GlobalTheory.T
