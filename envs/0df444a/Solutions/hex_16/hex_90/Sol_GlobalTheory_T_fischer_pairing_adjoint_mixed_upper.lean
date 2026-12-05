-- Prove2me | solution 1 for GlobalTheory.T.fischer_pairing_adjoint_mixed_upper
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:00.554226+00:00
-- url     : https://prove2.me/submissions/28ec53d7-eaef-4a5c-8da7-40958cef2e7c

import Mathlib
import Definitions.hex_ef.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedUpper
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedUpperStatement
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_CharPair_pair_fockAct1_embS_up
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
theorem solution : ∀ (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (a : Fin P) (b : Fin Q) (G : Mdl P Q) (f : Pol P Q 0 S), GlobalTheory.DefLift.BilFischer.pair (fockAct1 P Q 0 S (Eab (Sum.inl a) (Sum.inr b)) f) (embS P Q S h k' G) = GlobalTheory.DefLift.BilFischer.pair f (embS P Q S h k' (opS P Q S k' (Sum.inl a) (Sum.inr b) G)) := by
  first | exact @GlobalTheory.CharPair.pair_fockAct1_embS_up | exact GlobalTheory.CharPair.pair_fockAct1_embS_up | (intros; apply GlobalTheory.CharPair.pair_fockAct1_embS_up <;> assumption)
