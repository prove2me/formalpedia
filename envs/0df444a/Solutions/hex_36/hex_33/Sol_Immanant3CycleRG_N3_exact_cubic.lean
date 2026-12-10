-- Prove2me | solution 1 for Immanant3CycleRG.N3_exact_cubic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:57:56.744585+00:00
-- url     : https://prove2.me/submissions/9bd03d01-726e-4c9a-8458-95b799e37cb7

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (w : Int) (k : Nat) :
    3 * N3_sum w k =
    -2 * ((k : Int) * (k : Int) * (k : Int)) +
    3 * w * ((k : Int) * (k : Int)) -
    (3 * w - 2) * (k : Int) := by
  induction k with
  | zero =>
    simp [N3_sum]
  | succ n ih =>
    unfold N3_sum
    rw [Int.mul_add, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_succ n
    rw [hcast]
    generalize (n : Int) = x
    have hcube : (x + 1) * (x + 1) * (x + 1) = x * x * x + 3 * (x * x) + 3 * x + 1 := by
      rw [Int.add_mul x 1 (x + 1), Int.one_mul, Int.mul_add x x 1, Int.mul_one]
      have hsq : x * x + x + (x + 1) = x * x + 2 * x + 1 := by omega
      rw [hsq, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one]
      have h2x : 2 * x * x = 2 * (x * x) := Int.mul_assoc 2 x x
      rw [h2x]
      omega
    have hsq : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have hterm : 3 * (2 * x * (w - 1 - x)) = 6 * (w * x) - 6 * x - 6 * (x * x) := by
      rw [Int.mul_sub (2 * x) (w - 1) x, Int.mul_sub (2 * x) w 1, Int.mul_one,
          Int.mul_sub 3 (2 * x * w - 2 * x) (2 * x * x), Int.mul_sub 3 (2 * x * w) (2 * x)]
      have h1 : 3 * (2 * x * w) = 6 * (w * x) := by
        rw [Int.mul_assoc 2 x w, Int.mul_comm x w, ← Int.mul_assoc 3 2 (w * x)]
        rfl
      have h2 : 3 * (2 * x) = 6 * x := by rw [← Int.mul_assoc 3 2 x]; rfl
      have h3 : 3 * (2 * x * x) = 6 * (x * x) := by
        rw [Int.mul_assoc 2 x x, ← Int.mul_assoc 3 2 (x * x)]; rfl
      rw [h1, h2, h3]
    have h3w1 : 3 * w * (x * x + 2 * x + 1) = 3 * w * (x * x) + 6 * (w * x) + 3 * w := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one]
      have hwx : 3 * w * (2 * x) = 6 * (w * x) := by
        rw [← Int.mul_assoc (3 * w) 2 x, Int.mul_comm (3 * w) 2, ← Int.mul_assoc 2 3 w,
            Int.mul_assoc (2 * 3) w x]
        rfl
      rw [hwx]
    have h3w2 : (3 * w - 2) * (x + 1) = (3 * w - 2) * x + 3 * w - 2 := by
      rw [Int.mul_add, Int.mul_one]; omega
    rw [hcube, hsq, hterm, h3w1, h3w2]
    have hneg2 : -2 * (x * x * x + 3 * (x * x) + 3 * x + 1) =
        -2 * (x * x * x) - 6 * (x * x) - 6 * x - 2 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
      have ha : -2 * (3 * (x * x)) = -(6 * (x * x)) := by
        rw [← Int.mul_assoc (-2) 3 (x * x)]; omega
      have hb : -2 * (3 * x) = -(6 * x) := by
        rw [← Int.mul_assoc (-2) 3 x]; omega
      omega
    rw [hneg2]
    omega
