-- Prove2me | solution 1 for GlobalTheory.CxCoh.JoinedTwoProof.joinedTwo_inst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:30:56.39345+00:00
-- url     : https://prove2.me/submissions/c68a6eaa-de0a-42cc-9d64-fd559aeac766

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_4a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyTwoInstances
import Theorems.hex_f5.hex_41.Thm_GlobalTheory_CxCoh_JoinedTwoProof_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.JoinedTwoProof
universe a b
namespace GlobalTheory.CxCoh.JoinedTwoProof
theorem _root_.solution : JoinedTwo.{1,1} ∧ JoinedTwo.{1,0} ∧ JoinedTwo.{0,0} := ⟨main, main, main⟩
end GlobalTheory.CxCoh.JoinedTwoProof
