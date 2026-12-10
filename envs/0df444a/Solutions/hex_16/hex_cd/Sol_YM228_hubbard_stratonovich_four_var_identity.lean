-- Prove2me | solution 1 for YM228.hubbard_stratonovich_four_var_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:21:08.210707+00:00
-- url     : https://prove2.me/submissions/7d9b03a4-9dec-47c9-a7a4-907e103c26c1

import Theorems.hex_cc.hex_a6.Thm_YM228_add_assoc_z
import Theorems.hex_5f.hex_81.Thm_YM228_add_comm_z
import Theorems.hex_a9.hex_64.Thm_YM228_add_mul_z
import Theorems.hex_11.hex_09.Thm_YM228_mul_add_z
import Theorems.hex_d8.hex_4a.Thm_YM228_mul_comm_z
import Theorems.hex_fe.hex_df.Thm_YM228_two_mul_z

open YM228

theorem solution (c0 c1 c2 c3 : Nat) :
    ((c0 + c1) + (c2 + c3)) * ((c0 + c1) + (c2 + c3)) =
    ((c0 * c0 + c1 * c1) + (c2 * c2 + c3 * c3)) +
    2 * (((c0 * c1 + c2 * c3) + (c0 * c2 + c0 * c3)) + (c1 * c2 + c1 * c3)) := by
  have sq2 (x y : Nat) : (x + y) * (x + y) = (x * x + y * y) + 2 * (x * y) := by
    rw [add_mul_z, mul_add_z, mul_add_z, mul_comm_z y x]
    rw [add_assoc_z (x * x) (x * y), ← add_assoc_z (x * y) (x * y)]
    rw [← two_mul_z (x * y)]
    rw [add_comm_z (2 * (x * y)) (y * y), ← add_assoc_z (x * x) (y * y)]
  rw [sq2 (c0 + c1) (c2 + c3), sq2 c0 c1, sq2 c2 c3]
  have cross : (c0 + c1) * (c2 + c3) = (c0 * c2 + c0 * c3) + (c1 * c2 + c1 * c3) := by
    rw [add_mul_z, mul_add_z, mul_add_z]
  rw [cross]
  -- Swap ((A + 2*a) + (B + 2*b)) + 2*C = (A + B) + 2*((a + b) + C)
  have swap4 (p q r s : Nat) : (p + q) + (r + s) = (p + r) + (q + s) := by
    rw [add_assoc_z p q (r + s), ← add_assoc_z q r s, add_comm_z q r, add_assoc_z r q s, ← add_assoc_z p r (q + s)]
  rw [swap4 (c0 * c0 + c1 * c1) (2 * (c0 * c1)) (c2 * c2 + c3 * c3) (2 * (c2 * c3))]
  rw [add_assoc_z ((c0 * c0 + c1 * c1) + (c2 * c2 + c3 * c3))]
  rw [← mul_add_z 2 (c0 * c1) (c2 * c3)]
  rw [← mul_add_z 2 (c0 * c1 + c2 * c3) ((c0 * c2 + c0 * c3) + (c1 * c2 + c1 * c3))]
  rw [← add_assoc_z (c0 * c1 + c2 * c3) (c0 * c2 + c0 * c3) (c1 * c2 + c1 * c3)]
