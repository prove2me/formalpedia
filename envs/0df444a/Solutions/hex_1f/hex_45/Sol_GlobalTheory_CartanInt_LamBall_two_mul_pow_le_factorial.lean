-- Prove2me | solution 1 for GlobalTheory.CartanInt.LamBall.two_mul_pow_le_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:51:04.782856+00:00
-- url     : https://prove2.me/submissions/113481b7-1b74-478e-85b4-2a7e1a9e03c4

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULe
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_CartanInt_LamBall_pow_self_le_factorial_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.LamBall
open Formalism.BasicNotions Matrix MeasureTheory
namespace GlobalTheory.CartanInt.LamBall
theorem _root_.solution (N : ℕ) : (2 * N) ^ N ≤ (2 * N).factorial := by
  have h := pow_self_le_factorial_sq (2 * N)
  rw [pow_mul'] at h
  exact (Nat.pow_le_pow_iff_left two_ne_zero).1 h
end GlobalTheory.CartanInt.LamBall
