-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.thm3_layer_sum_and_divisibility_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:55:28.806272+00:00
-- url     : https://prove2.me/submissions/22a2008a-5290-4000-bf8e-f72abc74c99b

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution (n k D : Nat)
    (hbound : 2 * D * k ≤ n + 2 * k - 1) (hn : n ≥ 1) :
    (layerSum n k D + k * D * (D - 1) = D * (n - 1)) ∧
    (D ∣ layerSum n k D) := by
  have hsum : layerSum n k D + k * D * (D - 1) = D * (n - 1) := by
    induction D with
    | zero => simp [layerSum]
    | succ d ih =>
      have hb_prev : 2 * d * k ≤ n + 2 * k - 1 :=
        Nat.le_trans (Nat.mul_le_mul_right k (by omega)) hbound
      have ih' := ih hb_prev
      simp only [layerSum]
      have hterm : 2 * d * k ≤ n - 1 := by
        have h2d : 2 * (d + 1) * k = 2 * d * k + 2 * k := by
          calc 2 * (d + 1) * k = (2 * d + 2) * k := by rw [show 2 * (d + 1) = 2 * d + 2 by omega]
            _ = 2 * d * k + 2 * k := Nat.add_mul (2 * d) 2 k
        omega
      have hdiff : k * (d + 1) * d = k * d * (d - 1) + 2 * d * k := by
        cases d with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel m 1]
          have hL : k * (m + 1 + 1) * (m + 1) = k * (m + 1) * (m + 1) + k * (m + 1) := by
            rw [Nat.mul_add k (m + 1) 1, Nat.mul_one, Nat.add_mul]
          have hR : k * (m + 1) * (m + 1) = k * (m + 1) * m + k * (m + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          have h2 : 2 * (m + 1) * k = k * (m + 1) + k * (m + 1) := by
            calc 2 * (m + 1) * k = ((m + 1) + (m + 1)) * k := by rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega]
              _ = (m + 1) * k + (m + 1) * k := Nat.add_mul _ _ _
              _ = k * (m + 1) + k * (m + 1) := by rw [Nat.mul_comm (m + 1) k]
          rw [hL, hR, h2]
          omega
      rw [Nat.add_sub_cancel d 1, hdiff, Nat.add_mul, Nat.one_mul]
      omega
  refine ⟨hsum, ?_⟩
  have hls : layerSum n k D = D * (n - 1) - k * D * (D - 1) := by omega
  rw [hls]
  have hcomm : k * D * (D - 1) = D * (k * (D - 1)) := by
    calc k * D * (D - 1) = (D * k) * (D - 1) := by rw [Nat.mul_comm k D]
      _ = D * (k * (D - 1)) := Nat.mul_assoc D k (D - 1)
  exact Nat.dvd_sub (Nat.dvd_mul_right D (n - 1)) (by rw [hcomm]; exact Nat.dvd_mul_right D _)
