-- Prove2me | solution 1 for P2M_GlobalTheory_T_hom_eq_zero_of_isConn_of_isEt__4899d0127ac7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:46.235863+00:00
-- url     : https://prove2.me/submissions/2d0b2666-0e33-4bf6-b7c6-b9fb6baf6afd

import Mathlib
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEtStatement
import Theorems.hex_b8.hex_26.Thm_GlobalTheory_PDivGroup_hom_eq_zero_of_isConn_of_isEt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G H : PDivGroup p k), G.IsConn → H.IsEt → (∀ f : G ⟶ H, f = 0) ∧ ∀ f : H ⟶ G, f = 0 := by
  first | exact @GlobalTheory.PDivGroup.hom_eq_zero_of_isConn_of_isEt | exact GlobalTheory.PDivGroup.hom_eq_zero_of_isConn_of_isEt | (intros; apply GlobalTheory.PDivGroup.hom_eq_zero_of_isConn_of_isEt <;> assumption)
end _root_.GlobalTheory.T
