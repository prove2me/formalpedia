-- Prove2me | solution 1 for GlobalTheory.PowerSumSmul.psum_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:45.126439+00:00
-- url     : https://prove2.me/submissions/d93b77f5-1578-4aa2-a054-8f1962635433

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.PowerSumSmul
theorem _root_.solution (r : ι → Fin N → ℝ) (c : ℝ) (τ : ι) (m : ℕ) :
    psum (fun τ i => c * r τ i) τ m = c * psum r τ m := by
  unfold psum
  rw [Finset.mul_sum]
end GlobalTheory.PowerSumSmul
