-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.twist_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:52.441543+00:00
-- url     : https://prove2.me/submissions/0282ad39-0176-4616-8374-cf745c905e27

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_c6.hex_4d.Thm_LateralTheory_E_TorSecPf_eps_mul_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (hε : CompleteOrthogonalIdempotents ε) (z : ZMod q → A) (j : ZMod q) :
    ∑ c, ε c * (∑ d, ε d * z (j + c - d)) = z j := by
  rw [Finset.sum_congr rfl fun c _ => by rw [eps_mul_sum hε c, add_sub_cancel_right], ← Finset.sum_mul,
    hε.complete, one_mul]
end LateralTheory.E.TorSecPf
