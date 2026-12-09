-- Prove2me | solution 1 for Airr_9H3VM3.ym226_sun_coercivity_boost_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:59:19.815422+00:00
-- url     : https://prove2.me/submissions/d77091cf-969a-4470-be85-6bea4040f5c9

import Theorems.hex_48.hex_f8.Thm_Airr_9H3VM3_add_assoc_z
import Theorems.hex_ea.hex_f3.Thm_Airr_9H3VM3_add_comm_z
import Theorems.hex_d8.hex_4b.Thm_Airr_9H3VM3_le_add_right_z
import Theorems.hex_91.hex_06.Thm_Airr_9H3VM3_lt_add_succ_z
import Theorems.hex_05.hex_66.Thm_Airr_9H3VM3_mul_add_z
import Theorems.hex_b2.hex_db.Thm_Airr_9H3VM3_two_mul_z

open Airr_9H3VM3

theorem solution (k : Nat) :
    let N := k + 2
    (N - 1) + 1 = N ∧ N - 1 < N ∧ 2 * (N - 1) ≥ N := by
  dsimp only
  have hsub : (k + 2) - 1 = k + 1 := rfl
  rw [hsub]
  refine ⟨rfl, lt_add_succ_z (k + 1) 0, ?_⟩
  have h2 : 2 * (k + 1) = (k + 2) + k := by
    calc
      2 * (k + 1) = 2 * k + 2 * 1 := mul_add_z 2 k 1
      _ = (k + k) + 2 := congrArg (· + 2) (two_mul_z k)
      _ = k + (k + 2) := add_assoc_z k k 2
      _ = (k + 2) + k := add_comm_z k (k + 2)
  rw [h2]
  exact le_add_right_z (k + 2) k
