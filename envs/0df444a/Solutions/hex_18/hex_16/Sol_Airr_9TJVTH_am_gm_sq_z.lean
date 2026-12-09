-- Prove2me | solution 1 for Airr_9TJVTH.am_gm_sq_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:19:56.41346+00:00
-- url     : https://prove2.me/submissions/5d87769f-62f6-4f46-9e65-95309e2e8b65

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_8e.hex_25.Thm_Airr_9TJVTH_add_comm_z
import Theorems.hex_b5.hex_f9.Thm_Airr_9TJVTH_add_mul_z
import Theorems.hex_86.hex_b1.Thm_Airr_9TJVTH_eq_add_of_le_z
import Theorems.hex_4c.hex_13.Thm_Airr_9TJVTH_le_add_right_z
import Theorems.hex_15.hex_27.Thm_Airr_9TJVTH_nat_le_total_z
import Theorems.hex_e5.hex_1b.Thm_Airr_9TJVTH_two_mul_z

open Airr_9TJVTH

theorem solution (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  have hcase : ∀ x y : Nat, x ≤ y → 2 * (x * y) ≤ x * x + y * y := by
    intro x y hxy
    rcases eq_add_of_le_z hxy with ⟨d, rfl⟩
    have h1 : 2 * (x * (x + d)) = x * x + (x * x + (x * d + x * d)) := by
      calc
        2 * (x * (x + d)) = x * (x + d) + x * (x + d) := two_mul_z _
        _ = (x * x + x * d) + (x * x + x * d) := by rw [Nat.mul_add]
        _ = x * x + (x * d + (x * x + x * d)) := Nat.add_assoc _ _ _
        _ = x * x + ((x * d + x * x) + x * d) := congrArg (x * x + ·) (Nat.add_assoc _ _ _).symm
        _ = x * x + ((x * x + x * d) + x * d) := congrArg (fun t => x * x + (t + x * d)) (add_comm_z _ _)
        _ = x * x + (x * x + (x * d + x * d)) := congrArg (x * x + ·) (Nat.add_assoc _ _ _)
    have h2 : x * x + (x + d) * (x + d) = x * x + (x * x + (x * d + x * d)) + d * d := by
      have hsq : (x + d) * (x + d) = (x * x + (x * d + x * d)) + d * d := by
        calc
          (x + d) * (x + d) = (x + d) * x + (x + d) * d := Nat.mul_add _ _ _
          _ = (x * x + d * x) + (x * d + d * d) := by rw [add_mul_z, add_mul_z]
          _ = (x * x + x * d) + (x * d + d * d) := by rw [Nat.mul_comm d x]
          _ = x * x + (x * d + (x * d + d * d)) := Nat.add_assoc _ _ _
          _ = x * x + ((x * d + x * d) + d * d) := congrArg (x * x + ·) (Nat.add_assoc _ _ _).symm
          _ = (x * x + (x * d + x * d)) + d * d := (Nat.add_assoc _ _ _).symm
      rw [hsq, ← Nat.add_assoc]
    rw [h1, h2]
    exact le_add_right_z _ _
  rcases nat_le_total_z a b with h | h
  · exact hcase a b h
  · have h' := hcase b a h
    rw [Nat.mul_comm b a, add_comm_z (b * b) (a * a)] at h'
    exact h'
