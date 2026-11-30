-- Prove2me | solution 1 for LateralTheory.DivDb.CycSpec_qzkPf.iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:52:41.49366+00:00
-- url     : https://prove2.me/submissions/4007ac82-971f-4aa9-b3c2-4aab62ac1f90

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_6e.hex_50.Def_Development_EtaleCohomology_DivisorCycles_CycSpecQzkPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycSpec_qzkPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.CycSpec_qzkPf
theorem _root_.solution {p : Fin n → Mat C N} {y : Mat C N} {π : Equiv.Perm (Fin n)}
    (h : ∀ j, y * p j = p (π j) * y) (m : ℕ) (r : Fin n) : y ^ m * p r = p ((π ^ m) r) * y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : (π ^ (m + 1)) r = π ((π ^ m) r) := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [e1, pow_succ' y, mul_assoc, ih, ← mul_assoc, h, mul_assoc]
end LateralTheory.DivDb.CycSpec_qzkPf
