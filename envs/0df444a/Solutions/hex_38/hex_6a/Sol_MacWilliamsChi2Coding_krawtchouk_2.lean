-- Prove2me | solution 1 for MacWilliamsChi2Coding.krawtchouk_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:35:46.984018+00:00
-- url     : https://prove2.me/submissions/e194bab0-6146-47ab-9a9f-c77887c1fcf1

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_3a.hex_c2.Thm_MacWilliamsChi2Coding_choose_one_right
import Theorems.hex_5d.hex_16.Thm_MacWilliamsChi2Coding_choose_two_right
import Theorems.hex_63.hex_ff.Thm_MacWilliamsChi2Coding_choose_zero_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n q x : Nat) (hx : x ≤ n) :
    2 * krawtchouk n q 2 x =
    (q : Int) * (q : Int) * ((x : Int) * (x : Int))
    + (q : Int) * ((q : Int) - 2 - 2 * (n : Int) * ((q : Int) - 1)) * (x : Int)
    + (n : Int) * ((n : Int) - 1) * (((q : Int) - 1) * ((q : Int) - 1)) := by
  have hcx : 2 * (choose x 2 : Int) = (x : Int) * ((x : Int) - 1) := by
    have hc := choose_two_right x
    cases x with
    | zero => simp [choose]
    | succ m =>
      have hcast1 : ((2 * choose (m + 1) 2 : Nat) : Int) = (((m + 1) * m : Nat) : Int) := by
        rw [hc]; simp
      have hL : ((2 * choose (m + 1) 2 : Nat) : Int) = 2 * (choose (m + 1) 2 : Int) :=
        Int.natCast_mul 2 (choose (m + 1) 2)
      have hR : (((m + 1) * m : Nat) : Int) = ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) - 1) := by
        rw [Int.natCast_mul]
        have hm : ((m : Nat) : Int) = ((m + 1 : Nat) : Int) - 1 := by omega
        rw [hm]
      omega
  have hcn : 2 * (choose (n - x) 2 : Int) = ((n : Int) - (x : Int)) * ((n : Int) - (x : Int) - 1) := by
    have hc := choose_two_right (n - x)
    cases hd : n - x with
    | zero =>
      have : (n : Int) - (x : Int) = 0 := by omega
      simp [choose, this]
    | succ m =>
      rw [hd] at hc
      have hcast1 : ((2 * choose (m + 1) 2 : Nat) : Int) = (((m + 1) * m : Nat) : Int) := by
        rw [hc]; simp
      have hL : ((2 * choose (m + 1) 2 : Nat) : Int) = 2 * (choose (m + 1) 2 : Int) :=
        Int.natCast_mul 2 (choose (m + 1) 2)
      have hR : (((m + 1) * m : Nat) : Int) = ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) - 1) := by
        rw [Int.natCast_mul]
        have hm : ((m : Nat) : Int) = ((m + 1 : Nat) : Int) - 1 := by omega
        rw [hm]
      have hmeq : ((m + 1 : Nat) : Int) = (n : Int) - (x : Int) := by omega
      rw [hmeq] at hR
      omega
  have hsub : ((n - x : Nat) : Int) = (n : Int) - (x : Int) := by omega
  let Q : Int := (q : Int) - 1
  let X : Int := (x : Int)
  let N : Int := (n : Int)
  have hqeq : (q : Int) = Q + 1 := by omega
  have hunf : krawtchouk n q 2 x =
      (Q * Q) * (choose (n - x) 2 : Int)
      - Q * (X * (N - X))
      + (choose x 2 : Int) := by
    have hstep : krawtchouk n q 2 x =
        ((q : Int) - 1) * ((q : Int) - 1) * (choose (n - x) 2 : Int)
        + -(((q : Int) - 1) * (x : Int) * ((n - x : Nat) : Int))
        + (choose x 2 : Int) := by
      simp [krawtchouk, sumRange, intPow, choose_zero_right, choose_one_right, Int.neg_mul]
    rw [hstep, hsub]
    have hm : Q * X * (N - X) = Q * (X * (N - X)) := Int.mul_assoc Q X (N - X)
    change (Q * Q) * (choose (n - x) 2 : Int) + -(Q * X * (N - X)) + (choose x 2 : Int) =
      (Q * Q) * (choose (n - x) 2 : Int) - Q * (X * (N - X)) + (choose x 2 : Int)
    rw [hm]
    omega
  have hL : 2 * krawtchouk n q 2 x =
      (Q * Q) * ((N - X) * (N - X - 1)) - 2 * Q * (X * (N - X)) + X * (X - 1) := by
    rw [hunf, Int.mul_add, Int.mul_sub]
    have ha : 2 * ((Q * Q) * (choose (n - x) 2 : Int)) = (Q * Q) * (2 * (choose (n - x) 2 : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 (Q * Q), Int.mul_assoc]
    have hb : 2 * (Q * (X * (N - X))) = 2 * Q * (X * (N - X)) := (Int.mul_assoc _ _ _).symm
    rw [ha, hb, hcn, hcx]
  rw [hL]
  have hQsub : (Q + 1) - 1 = Q := by omega
  have hgoal :
      (q : Int) * (q : Int) * ((x : Int) * (x : Int))
      + (q : Int) * ((q : Int) - 2 - 2 * (n : Int) * ((q : Int) - 1)) * (x : Int)
      + (n : Int) * ((n : Int) - 1) * (((q : Int) - 1) * ((q : Int) - 1)) =
      (Q + 1) * (Q + 1) * (X * X) + (Q + 1) * (Q + 1 - 2 - 2 * N * Q) * X + N * (N - 1) * (Q * Q) := by
    rw [hqeq, hQsub]
  rw [hgoal]
  have e1 : (N - X) * (N - X - 1) = N * N - N * X - N - (X * N - X * X - X) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
  have e2 : X * (N - X) = X * N - X * X := Int.mul_sub _ _ _
  have e3 : X * (X - 1) = X * X - X := by rw [Int.mul_sub, Int.mul_one]
  have e4 : (Q + 1) * (Q + 1) * (X * X) =
      (Q * Q) * (X * X) + 2 * Q * (X * X) + X * X := by
    have ha : (Q + 1) * (Q + 1) = Q * Q + 2 * Q + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
      omega
    rw [ha, Int.add_mul, Int.add_mul, Int.one_mul]
  have e5 : (Q + 1) * (Q + 1 - 2 - 2 * N * Q) * X =
      (Q * Q) * X - X - 2 * ((Q * Q) * (N * X)) - 2 * (Q * (N * X)) := by
    have ha : Q + 1 - 2 - 2 * N * Q = (Q - 1) - 2 * N * Q := by omega
    rw [ha, Int.mul_sub, Int.sub_mul]
    have hb : (Q + 1) * (Q - 1) = Q * Q - 1 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
      omega
    have hc : (Q + 1) * (2 * N * Q) * X = 2 * ((Q * Q) * (N * X)) + 2 * (Q * (N * X)) := by
      rw [Int.add_mul, Int.one_mul, Int.add_mul]
      have hd1 : Q * (2 * N * Q) * X = 2 * ((Q * Q) * (N * X)) := by
        calc
          Q * (2 * N * Q) * X
              = (Q * (Q * (2 * N))) * X := by rw [Int.mul_comm (2 * N) Q]
          _   = ((Q * Q) * (2 * N)) * X := by rw [← Int.mul_assoc Q Q (2 * N)]
          _   = (2 * ((Q * Q) * N)) * X := by
                  rw [← Int.mul_assoc (Q * Q) 2 N, Int.mul_comm (Q * Q) 2, Int.mul_assoc 2 (Q * Q) N]
          _   = 2 * ((Q * Q) * (N * X)) := by
                  rw [Int.mul_assoc 2 ((Q * Q) * N) X, Int.mul_assoc (Q * Q) N X]
      have hd2 : 2 * N * Q * X = 2 * (Q * (N * X)) := by
        rw [Int.mul_assoc 2 N Q, Int.mul_comm N Q, Int.mul_assoc 2 (Q * N) X, Int.mul_assoc Q N X]
      rw [hd1, hd2]
    rw [hb, Int.sub_mul, Int.one_mul, hc]
    omega
  have e6 : N * (N - 1) * (Q * Q) = (Q * Q) * (N * N) - (Q * Q) * N := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_comm (N * N) (Q * Q), Int.mul_comm N (Q * Q)]
  have e7 : (Q * Q) * (N * N - N * X - N - (X * N - X * X - X)) =
      (Q * Q) * (N * N) - (Q * Q) * (N * X) - (Q * Q) * N
      - ((Q * Q) * (X * N) - (Q * Q) * (X * X) - (Q * Q) * X) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have e8 : 2 * Q * (X * N - X * X) = 2 * (Q * (X * N)) - 2 * (Q * (X * X)) := by
    rw [Int.mul_sub, Int.mul_assoc 2 Q (X * N), Int.mul_assoc 2 Q (X * X)]
  have e9 : 2 * Q * (X * X) = 2 * (Q * (X * X)) := Int.mul_assoc 2 Q (X * X)
  have hXN : X * N = N * X := Int.mul_comm X N
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, hXN]
  omega
