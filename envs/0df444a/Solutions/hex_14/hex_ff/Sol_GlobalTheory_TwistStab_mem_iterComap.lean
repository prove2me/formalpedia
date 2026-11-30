-- Prove2me | solution 1 for GlobalTheory.TwistStab.mem_iterComap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:38.870335+00:00
-- url     : https://prove2.me/submissions/d9ab1fc0-0b13-454e-ad84-c2ec3f1003ec

import Mathlib
import Definitions.hex_13.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecomposition
import Theorems.hex_88.hex_a3.Thm_GlobalTheory_TwistStab_iterComap_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.TwistStab
variable {H : Type} [Group H]
namespace GlobalTheory.TwistStab
theorem _root_.solution (T : H →* H) (K : Subgroup H) :
    ∀ (n : ℕ) (x : H), x ∈ iterComap T K n ↔ (⇑T)^[n] x ∈ K
  | 0, _ => Iff.rfl
  | n + 1, x => by
    rw [iterComap_succ, Subgroup.mem_comap, solution T K n, Function.iterate_succ_apply]
end GlobalTheory.TwistStab
