-- Prove2me | solution 1 for GlobalTheory.WeakBddSchwartz.pair_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:29:49.320927+00:00
-- url     : https://prove2.me/submissions/fe90e6ed-8594-4cb5-82ea-953f39614a57

import Mathlib
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.WeakBddSchwartz
variable {ι : Type}
namespace GlobalTheory.WeakBddSchwartz
theorem _root_.solution [DecidableEq ι] (a : ι → ℂ) (M : ℝ) (h : ∀ i, ‖a i‖ ≤ M) (i : ι) :
    pair a M h (lp.single 1 i 1) = a i := by
  rw [pair_apply, tsum_eq_single i]
  · simp [lp.coeFn_single]
  · intro j hj
    simp [lp.coeFn_single, Pi.single_apply, hj]
end GlobalTheory.WeakBddSchwartz
