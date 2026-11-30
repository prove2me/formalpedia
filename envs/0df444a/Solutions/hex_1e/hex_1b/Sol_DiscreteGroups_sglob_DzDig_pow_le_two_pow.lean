-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.pow_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:01:20.059351+00:00
-- url     : https://prove2.me/submissions/d219cecf-d831-47c7-b8e0-6bf1d8c4d76a

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
import Theorems.hex_c8.hex_ba.Thm_DiscreteGroups_sglob_DzDig_pow_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {p n : ℕ} (hn : 1 ≤ n) (h16 : 16 * n ^ 2 < p) : p ^ (2 * n) ≤ 2 ^ p := by
  have hs : 0 < 2 * n := by omega
  have ht : 4 * (2 * n) ≤ p / (2 * n) := by
    rw [Nat.le_div_iff_mul_le hs]
    nlinarith
  have hp1 : p < (p / (2 * n) + 1) * (2 * n) := by
    nlinarith [Nat.div_add_mod p (2 * n), Nat.mod_lt p hs]
  have ht4 : 4 ≤ p / (2 * n) := by omega
  have hpt : p ≤ 2 ^ (p / (2 * n)) := by
    nlinarith [Nat.mul_le_mul_left (p / (2 * n) + 1) ht, pow_bound (p / (2 * n)) ht4]
  calc p ^ (2 * n) ≤ (2 ^ (p / (2 * n))) ^ (2 * n) := Nat.pow_le_pow_left hpt _
    _ = 2 ^ (p / (2 * n) * (2 * n)) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self p (2 * n))
end DiscreteGroups.sglob.DzDig
