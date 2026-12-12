-- Prove2me | solution 1 for BesselTuranWronskianV3.wronskian_exact_antisymmetrization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:15:40.879549+00:00
-- url     : https://prove2.me/submissions/36043378-60aa-4f9a-814c-b7c3fb3d2d3e

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2
import Theorems.hex_2c.hex_de.Thm_BesselTuranWronskianV3_sum1N_add
import Theorems.hex_7b.hex_99.Thm_BesselTuranWronskianV3_sum1N_mul_left
import Theorems.hex_88.hex_45.Thm_BesselTuranWronskianV3_sum1N_mul_right
import Theorems.hex_67.hex_e1.Thm_BesselTuranWronskianV3_sum1N_sub

open BesselTuranWronskianV3

theorem solution (N : Nat) (A B S C : Nat -> Int) :
    sum1N N (fun m => (m : Int) * A m * C m) * sum1N N (fun n => B n * S n) -
    sum1N N (fun m => A m * S m) * sum1N N (fun n => (n : Int) * B n * C n) =
    sumPairs N (fun m n =>
      (A m * B n - A n * B m) * ((m : Int) * C m * S n - (n : Int) * S m * C n)) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sum1N, sumPairs]
    have hsplit : sum1N k (fun m =>
        (A m * B (k + 1) - A (k + 1) * B m) *
          ((m : Int) * C m * S (k + 1) - ((k + 1 : Nat) : Int) * S m * C (k + 1))) =
      sum1N k (fun m => (m : Int) * A m * C m) * (B (k + 1) * S (k + 1)) +
      (((k + 1 : Nat) : Int) * A (k + 1) * C (k + 1)) * sum1N k (fun m => B m * S m) -
      sum1N k (fun m => A m * S m) * (((k + 1 : Nat) : Int) * B (k + 1) * C (k + 1)) -
      (A (k + 1) * S (k + 1)) * sum1N k (fun m => (m : Int) * B m * C m) := by
      have hterm : ∀ m,
          (A m * B (k + 1) - A (k + 1) * B m) *
            ((m : Int) * C m * S (k + 1) - ((k + 1 : Nat) : Int) * S m * C (k + 1)) =
          ((m : Int) * A m * C m) * (B (k + 1) * S (k + 1)) +
          (((k + 1 : Nat) : Int) * A (k + 1) * C (k + 1)) * (B m * S m) -
          (A m * S m) * (((k + 1 : Nat) : Int) * B (k + 1) * C (k + 1)) -
          (A (k + 1) * S (k + 1)) * ((m : Int) * B m * C m) := by
        intro m; grind
      have hcongr : ∀ M (f g : Nat -> Int), (∀ m, f m = g m) -> sum1N M f = sum1N M g := by
        intro M f g h
        induction M with
        | zero => rfl
        | succ j ihj => simp [sum1N, ihj, h]
      rw [hcongr k _ _ hterm]
      rw [sum1N_sub, sum1N_sub, sum1N_add]
      rw [sum1N_mul_right, sum1N_mul_left, sum1N_mul_right, sum1N_mul_left]
    rw [← ih, hsplit]
    grind
