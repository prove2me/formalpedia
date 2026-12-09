-- Prove2me | solution 1 for Airr_9MBSZ3.ym223_casimir_strict_subadditivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:01:07.779678+00:00
-- url     : https://prove2.me/submissions/45a1c9c9-4e5f-424a-84c1-3564c56ec1ba

import Theorems.hex_b4.hex_2a.Thm_Airr_9MBSZ3_add_comm_z
import Theorems.hex_d4.hex_94.Thm_Airr_9MBSZ3_add_sub_cancel_z
import Theorems.hex_b2.hex_60.Thm_Airr_9MBSZ3_lt_add_succ_z

open Airr_9MBSZ3

theorem solution (m r : Nat) :
    let k := m + 2
    let N := k + r + 1
    k * (N - k) < k * (N - 1) := by
  dsimp only
  have hsub1 : (m + 2) + r + 1 - (m + 2) = r + 1 := by
    have heq : (m + 2) + r + 1 = (r + 1) + (m + 2) := by
      calc
        (m + 2) + r + 1 = (m + 2) + (r + 1) := Nat.add_assoc _ _ _
        _ = (r + 1) + (m + 2) := add_comm_z _ _
    rw [heq]
    exact add_sub_cancel_z (r + 1) (m + 2)
  have hsub2 : (m + 2) + r + 1 - 1 = (r + 1) + (m + 1) := by
    have heq : (m + 2) + r + 1 = ((r + 1) + (m + 1)) + 1 := by
      calc
        (m + 2) + r + 1 = ((m + 1) + 1) + r + 1 := rfl
        _ = ((m + 1) + (1 + r)) + 1 := congrArg (· + 1) (Nat.add_assoc (m + 1) 1 r)
        _ = ((m + 1) + (r + 1)) + 1 := congrArg (fun t => ((m + 1) + t) + 1) (add_comm_z 1 r)
        _ = ((r + 1) + (m + 1)) + 1 := congrArg (· + 1) (add_comm_z (m + 1) (r + 1))
    rw [heq]
    rfl
  rw [hsub1, hsub2]
  rw [Nat.mul_add (m + 2) (r + 1) (m + 1)]
  have hpos : (m + 2) * (m + 1) = (m + 2) * m + (m + 1) + 1 := rfl
  rw [hpos]
  exact lt_add_succ_z ((m + 2) * (r + 1)) ((m + 2) * m + (m + 1))
