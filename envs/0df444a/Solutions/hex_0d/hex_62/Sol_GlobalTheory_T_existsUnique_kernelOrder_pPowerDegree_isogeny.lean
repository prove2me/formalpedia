-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_kernelOrder_pPowerDegree_isogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:06:41.824386+00:00
-- url     : https://prove2.me/submissions/ff4fc4bc-25a3-4324-89d3-74c207d8273f

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueKernelOrderPPowerDegreeIsogeny
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueKernelOrderPPowerDegreeIsogenyStatement
import Theorems.hex_6f.hex_1b.Thm_GlobalTheory_Dieu_existsUnique_hasLogDeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (G Q : PDivGroup p k) (q : G ⟶ Q), IsIsog q → ∃! e : ℕ, HasLogDeg q e := by
  first | exact @GlobalTheory.Dieu.existsUnique_hasLogDeg | exact GlobalTheory.Dieu.existsUnique_hasLogDeg | (intros; apply GlobalTheory.Dieu.existsUnique_hasLogDeg <;> assumption)
end _root_.GlobalTheory.T
