-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.eq_zero_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:38.953168+00:00
-- url     : https://prove2.me/submissions/6c7d28d5-98df-4eb7-add6-2c0145d37dfe

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Theorems.hex_17.hex_63.Thm_GroundTheory_PAdicHodge_WittLift_sMod_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] [PerfectRing k p]
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution (x : 𝕎 k) (h : ∀ n, x ∈ Ideal.span {(p : 𝕎 k) ^ n}) : x = 0 :=
  IsHausdorff.haus' (I := Ideal.span {(p : 𝕎 k)}) x (fun n => by
    rw [sMod_iff, sub_zero]
    exact h n)
end GroundTheory.PAdicHodge.WittLift
