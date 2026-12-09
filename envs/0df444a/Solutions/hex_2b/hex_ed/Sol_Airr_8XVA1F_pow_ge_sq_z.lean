-- Prove2me | solution 1 for Airr_8XVA1F.pow_ge_sq_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:41:59.796258+00:00
-- url     : https://prove2.me/submissions/e0e08e3f-7977-4886-85d8-f8be80afe016

import Theorems.hex_b1.hex_78.Thm_Airr_8XVA1F_le_trans_z
import Theorems.hex_ac.hex_2f.Thm_Airr_8XVA1F_mul_le_mul_left_z

open Airr_8XVA1F

theorem solution (d : Nat) : ∀ m : Nat, 1 ≤ d → d * d ≤ d ^ (m + 2)
  | 0, _ => by
    have h : d ^ 2 = d * d := by
      calc
        d ^ 2 = d ^ 1 * d := rfl
        _ = (1 * d) * d := rfl
        _ = d * d := congrArg (· * d) (Nat.one_mul d)
    exact h.symm ▸ Nat.le.refl
  | m + 1, hd => by
    have ih := solution d m hd
    have hmul : d ^ (m + 2) * 1 ≤ d ^ (m + 2) * d := mul_le_mul_left_z (d ^ (m + 2)) hd
    have h1 : d ^ (m + 2) * 1 = d ^ (m + 2) := by
      calc
        d ^ (m + 2) * 1 = d ^ (m + 2) * 0 + d ^ (m + 2) := rfl
        _ = 0 + d ^ (m + 2) := rfl
        _ = d ^ (m + 2) := Nat.zero_add _
    have hmul' : d ^ (m + 2) ≤ d ^ (m + 2) * d :=
      Eq.mp (congrArg (· ≤ d ^ (m + 2) * d) h1) hmul
    exact le_trans_z ih hmul'
