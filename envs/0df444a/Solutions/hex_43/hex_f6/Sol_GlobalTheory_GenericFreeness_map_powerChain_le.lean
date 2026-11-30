-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.map_powerChain_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:53:52.682127+00:00
-- url     : https://prove2.me/submissions/7c0d0d92-ce1d-46d1-88c4-4b7e615769d4

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]
  {M : Type*} [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]
namespace GlobalTheory.GenericFreeness
theorem _root_.solution (t : Module.End T M) (N : Submodule T M) (d : ℕ) :
    (powerChain t N d).map t ≤ powerChain t N (d + 1) := by
  induction d with
  | zero => simp [powerChain]
  | succ d ih =>
    conv_lhs => rw [powerChain, Submodule.map_sup, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
      ← pow_succ']
    exact sup_le_sup_right ih _
end GlobalTheory.GenericFreeness
