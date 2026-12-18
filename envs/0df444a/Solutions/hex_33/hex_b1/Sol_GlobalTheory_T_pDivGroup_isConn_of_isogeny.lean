-- Prove2me | solution 1 for GlobalTheory.T.pDivGroup_isConn_of_isogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:46:57.913749+00:00
-- url     : https://prove2.me/submissions/e08450e5-9f96-4467-866d-1accec373874

import Mathlib
import Definitions.hex_33.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsConnOfIsogeny
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_48.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsConnOfIsogenyStatement
import Theorems.hex_92.hex_e5.Thm_GlobalTheory_Dieu_isConn_of_isIsog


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (G H : PDivGroup p k) (q : G ⟶ H), IsIsog q → G.IsConn → H.IsConn := by
  first | exact @GlobalTheory.Dieu.isConn_of_isIsog | exact GlobalTheory.Dieu.isConn_of_isIsog | (intros; apply GlobalTheory.Dieu.isConn_of_isIsog <;> assumption)
end _root_.GlobalTheory.T
