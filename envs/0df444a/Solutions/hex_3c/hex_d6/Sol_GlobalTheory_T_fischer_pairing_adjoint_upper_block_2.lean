-- Prove2me | solution 2 for GlobalTheory.T.fischer_pairing_adjoint_upper_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:29.123042+00:00
-- url     : https://prove2.me/submissions/b9a5da3e-c7fe-4b48-87d8-f10c974c4bc8

import Mathlib
import Definitions.hex_72.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlockStatement
import Theorems.hex_bd.hex_16.Thm_GlobalTheory_CharPair_ActSFirstBlock_pair_act_first_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (a a' : Fin P) (G : Mdl P Q) (f : Pol P Q 0 S), GlobalTheory.DefLift.BilFischer.pair (fockAct1 P Q 0 S (Eab (Sum.inl a) (Sum.inl a')) f) (embS P Q S h k' G) = GlobalTheory.DefLift.BilFischer.pair f (embS P Q S h k' (opS P Q S k' (Sum.inl a) (Sum.inl a') G)) := by
  first | exact @GlobalTheory.CharPair.ActSFirstBlock.pair_act_first_block | exact GlobalTheory.CharPair.ActSFirstBlock.pair_act_first_block | (intros; apply GlobalTheory.CharPair.ActSFirstBlock.pair_act_first_block <;> assumption)
end _root_.GlobalTheory.T
