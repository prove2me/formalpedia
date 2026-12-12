-- Prove2me | solution 1 for HarmonicFrameUncertainty.geomSum_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:41:55.485041+00:00
-- url     : https://prove2.me/submissions/b432d6e4-ecf3-4a13-a72a-4bfebe1f88a3

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_8c.hex_95.Thm_HarmonicFrameUncertainty_geomSum_symm_step
import Theorems.hex_bb.hex_0d.Thm_HarmonicFrameUncertainty_nat_pow_le_pow_left
import Theorems.hex_43.hex_29.Thm_HarmonicFrameUncertainty_rearrangement_two

open HarmonicFrameUncertainty

theorem solution (a b : Nat) (hba : b ≤ a) :
    ∀ n : Nat, 2 * geomSum a b n ≤ (n + 1) * (a ^ n + b ^ n)
  | 0 => by simp [geomSum]
  | n + 1 => by
    have ih := solution a b hba n
    have h1 : 2 * geomSum a b (n + 1) =
        (a ^ (n + 1) + b ^ (n + 1)) + (a + b) * geomSum a b n := by
      have e1 : geomSum a b (n + 1) = a ^ (n + 1) + b * geomSum a b n := rfl
      have e2 : geomSum a b (n + 1) = a * geomSum a b n + b ^ (n + 1) :=
        geomSum_symm_step a b n
      rw [Nat.add_mul]
      omega
    have hmul : (a + b) * (2 * geomSum a b n) ≤ (a + b) * ((n + 1) * (a ^ n + b ^ n)) :=
      Nat.mul_le_mul_left (a + b) ih
    have hrearr : (a + b) * (a ^ n + b ^ n) ≤ 2 * (a ^ (n + 1) + b ^ (n + 1)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have p1 : a * a ^ n = a ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have p2 : b * b ^ n = b ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have p3 := rearrangement_two a b (a ^ n) (b ^ n) hba (nat_pow_le_pow_left hba n)
      rw [p1, p2] at p3
      have p4 : b * a ^ n = a ^ n * b := Nat.mul_comm _ _
      omega
    have hchain : (a + b) * (2 * geomSum a b n) ≤ 2 * (n + 1) * (a ^ (n + 1) + b ^ (n + 1)) := by
      calc
        (a + b) * (2 * geomSum a b n)
            ≤ (a + b) * ((n + 1) * (a ^ n + b ^ n)) := hmul
        _ = (n + 1) * ((a + b) * (a ^ n + b ^ n)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (a + b) (n + 1), Nat.mul_assoc]
        _ ≤ (n + 1) * (2 * (a ^ (n + 1) + b ^ (n + 1))) := Nat.mul_le_mul_left (n + 1) hrearr
        _ = 2 * (n + 1) * (a ^ (n + 1) + b ^ (n + 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) 2]
    have hcomm : (a + b) * (2 * geomSum a b n) = 2 * ((a + b) * geomSum a b n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a + b) 2, Nat.mul_assoc]
    have h2 : 2 * (2 * geomSum a b (n + 1)) ≤ 2 * ((n + 1 + 1) * (a ^ (n + 1) + b ^ (n + 1))) := by
      rw [h1, Nat.mul_add, ← hcomm]
      have hr : 2 * ((n + 1 + 1) * (a ^ (n + 1) + b ^ (n + 1))) =
          2 * (a ^ (n + 1) + b ^ (n + 1)) + 2 * (n + 1) * (a ^ (n + 1) + b ^ (n + 1)) := by
        have z : n + 1 + 1 = 1 + (n + 1) := by omega
        rw [z, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
      omega
    omega
