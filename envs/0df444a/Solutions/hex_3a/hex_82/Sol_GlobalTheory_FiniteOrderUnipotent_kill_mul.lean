-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.kill_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:07.955257+00:00
-- url     : https://prove2.me/submissions/30eb8bbc-400b-42b4-b9f0-a5f397ed12ef

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_FiniteOrderUnipotent_end_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution {g k : ℕ} (N P : AddMonoid.End A) (hc : Commute N P)
    (hk : ∀ x : A, g • x = 0 → (N ^ k) x = 0) : ∀ x : A, g • x = 0 → ((N * P) ^ k) x = 0 := by
  intro x hx
  rw [hc.mul_pow k, end_mul_apply]
  apply hk
  rw [← map_nsmul, hx, map_zero]
end GlobalTheory.FiniteOrderUnipotent
