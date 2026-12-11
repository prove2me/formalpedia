-- Prove2me | solution 1 for YM185.z_butterfly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:49:03.09338+00:00
-- url     : https://prove2.me/submissions/997c90e7-9528-4dae-a238-ef2a47721e53

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_e9.hex_0d.Thm_YM185_nat_add_ac4
import Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c
import Theorems.hex_c3.hex_2c.Thm_YM185_nat_double
import Theorems.hex_4e.hex_79.Thm_YM185_nat_sq_add
import Theorems.hex_9f.hex_2c.Thm_YM185_nat_two_mul_add

open YM185

theorem solution (x y : Z) :
    (zsqP (zadd x y) + zsqP (zsub x y)) + 2 * (zsqN x + zsqN y) =
    2 * (zsqP x + zsqP y) + (zsqN (zadd x y) + zsqN (zsub x y)) := by
  let a := x.p; let b := x.m; let c := y.p; let d := y.m
  let C := 2 * ((a * c + b * d) + (a * d + b * c))
  -- Expand zsqP (zadd x y) + zsqP (zsub x y) = 2*(zsqP x + zsqP y) + C:
  have hp1 : (a + c) * (a + c) + (b + d) * (b + d) =
             ((a * a + b * b) + (c * c + d * d)) + 2 * (a * c + b * d) :=
    Eq.trans (nat_sq_add a c ▸ nat_sq_add b d ▸ rfl)
      (Eq.trans (nat_add_ac4 (a * a + c * c) (2 * (a * c)) (b * b + d * d) (2 * (b * d)))
        (Eq.trans (congrArg (· + (2 * (a * c) + 2 * (b * d))) (nat_add_ac4 (a * a) (c * c) (b * b) (d * d)))
          (congrArg (((a * a + b * b) + (c * c + d * d)) + ·) (nat_two_mul_add (a * c) (b * d)))))
  have hp2 : (a + d) * (a + d) + (b + c) * (b + c) =
             ((a * a + b * b) + (c * c + d * d)) + 2 * (a * d + b * c) :=
    Eq.trans (nat_sq_add a d ▸ nat_sq_add b c ▸ rfl)
      (Eq.trans (nat_add_ac4 (a * a + d * d) (2 * (a * d)) (b * b + c * c) (2 * (b * c)))
        (Eq.trans (congrArg (· + (2 * (a * d) + 2 * (b * c)))
          (Eq.trans (nat_add_ac4 (a * a) (d * d) (b * b) (c * c))
            (congrArg ((a * a + b * b) + ·) (Nat.add_comm (d * d) (c * c)))))
          (congrArg (((a * a + b * b) + (c * c + d * d)) + ·) (nat_two_mul_add (a * d) (b * c)))))
  have h2s : ((a * a + b * b) + (c * c + d * d)) + ((a * a + b * b) + (c * c + d * d)) =
             2 * ((a * a + b * b) + (c * c + d * d)) :=
    nat_double ((a * a + b * b) + (c * c + d * d))
  have hP : zsqP (zadd x y) + zsqP (zsub x y) = 2 * (zsqP x + zsqP y) + C :=
    Eq.trans (hp1 ▸ hp2 ▸ rfl)
      (Eq.trans (nat_add_ac4 _ (2 * (a * c + b * d)) _ (2 * (a * d + b * c)))
        (Eq.trans (congrArg (· + (2 * (a * c + b * d) + 2 * (a * d + b * c))) h2s)
          (congrArg (2 * (zsqP x + zsqP y) + ·) (nat_two_mul_add (a * c + b * d) (a * d + b * c)))))
  -- Expand zsqN (zadd x y) + zsqN (zsub x y) = 2*(zsqN x + zsqN y) + C:
  have hm1 : (a + c) * (b + d) = (a * b + c * d) + (a * d + b * c) :=
    Eq.trans (nat_add_mul_c a c (b + d))
      (Eq.trans (Nat.mul_add a b d ▸ Nat.mul_add c b d ▸ rfl)
        (Eq.trans (nat_add_ac4 (a * b) (a * d) (c * b) (c * d))
          (Eq.trans (congrArg ((a * b + c * b) + ·) (Nat.add_comm (a * d) (c * d)))
            (Eq.trans (nat_add_ac4 (a * b) (c * b) (c * d) (a * d))
              (congrArg ((a * b + c * d) + ·)
                (Eq.trans (Nat.add_comm (c * b) (a * d)) (congrArg (a * d + ·) (Nat.mul_comm c b))))))))
  have hm2 : (a + d) * (b + c) = (a * b + c * d) + (a * c + b * d) :=
    Eq.trans (nat_add_mul_c a d (b + c))
      (Eq.trans (Nat.mul_add a b c ▸ Nat.mul_add d b c ▸ rfl)
        (Eq.trans (nat_add_ac4 (a * b) (a * c) (d * b) (d * c))
          (Eq.trans (congrArg ((a * b + d * b) + ·) (Nat.add_comm (a * c) (d * c)))
            (Eq.trans (nat_add_ac4 (a * b) (d * b) (d * c) (a * c))
              (Eq.trans (congrArg (· + (d * b + a * c)) (congrArg (a * b + ·) (Nat.mul_comm d c)))
                (congrArg ((a * b + c * d) + ·)
                  (Eq.trans (Nat.add_comm (d * b) (a * c)) (congrArg (a * c + ·) (Nat.mul_comm d b)))))))))
  have h2ab : (a * b + c * d) + (a * b + c * d) = 2 * (a * b + c * d) :=
    nat_double (a * b + c * d)
  have hN0 : (a + c) * (b + d) + (a + d) * (b + c) =
             2 * (a * b + c * d) + ((a * c + b * d) + (a * d + b * c)) :=
    Eq.trans (hm1 ▸ hm2 ▸ rfl)
      (Eq.trans (nat_add_ac4 (a * b + c * d) (a * d + b * c) (a * b + c * d) (a * c + b * d))
        (Eq.trans (congrArg (· + ((a * d + b * c) + (a * c + b * d))) h2ab)
          (congrArg (2 * (a * b + c * d) + ·) (Nat.add_comm (a * d + b * c) (a * c + b * d)))))
  have hN : zsqN (zadd x y) + zsqN (zsub x y) = 2 * (zsqN x + zsqN y) + C :=
    Eq.trans (nat_two_mul_add ((a + c) * (b + d)) ((a + d) * (b + c)))
      (Eq.trans (congrArg (2 * ·) hN0)
        (Eq.trans (Nat.mul_add 2 (2 * (a * b + c * d)) ((a * c + b * d) + (a * d + b * c)))
          (congrArg (· + C) (congrArg (2 * ·) (nat_two_mul_add (a * b) (c * d)).symm))))
  -- Now both sides equal (2*(zsqP x + zsqP y) + 2*(zsqN x + zsqN y)) + C!
  have hL : (zsqP (zadd x y) + zsqP (zsub x y)) + 2 * (zsqN x + zsqN y) =
            (2 * (zsqP x + zsqP y) + 2 * (zsqN x + zsqN y)) + C :=
    Eq.trans (congrArg (· + 2 * (zsqN x + zsqN y)) hP)
      (Eq.trans (Nat.add_assoc (2 * (zsqP x + zsqP y)) C (2 * (zsqN x + zsqN y)))
        (Eq.trans (congrArg (2 * (zsqP x + zsqP y) + ·) (Nat.add_comm C (2 * (zsqN x + zsqN y))))
          (Nat.add_assoc (2 * (zsqP x + zsqP y)) (2 * (zsqN x + zsqN y)) C).symm))
  have hR : 2 * (zsqP x + zsqP y) + (zsqN (zadd x y) + zsqN (zsub x y)) =
            (2 * (zsqP x + zsqP y) + 2 * (zsqN x + zsqN y)) + C :=
    Eq.trans (congrArg (2 * (zsqP x + zsqP y) + ·) hN)
      (Nat.add_assoc (2 * (zsqP x + zsqP y)) (2 * (zsqN x + zsqN y)) C).symm
  exact Eq.trans hL hR.symm
