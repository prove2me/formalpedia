-- Prove2me | solution 1 for GlobalTheory.T.mem_zalg_commute_lie_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:04.486196+00:00
-- url     : https://prove2.me/submissions/201269d1-cf5b-4814-b87c-0bdf2b492d7a

import Mathlib
import Definitions.hex_ff.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieAction
import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_83.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieActionStatement
import Theorems.hex_8a.hex_ce.Thm_GlobalTheory_CuspRep_Zalg_mul_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : GlobalTheory.CuspRep.Lie E a) (z : Module.End ℂ (GlobalTheory.CuspRep.Sm E a)), z ∈ GlobalTheory.CuspRep.Zalg E a → z * GlobalTheory.CuspRep.lie E a X = GlobalTheory.CuspRep.lie E a X * z := by
  first | exact @GlobalTheory.CuspRep.Zalg_mul_lie | exact GlobalTheory.CuspRep.Zalg_mul_lie | (intros; apply GlobalTheory.CuspRep.Zalg_mul_lie <;> assumption)
end _root_.GlobalTheory.T
