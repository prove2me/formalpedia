-- Prove2me | solution 2 for YmCoexistence.mul_le_mul_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:18:09.745923+00:00
-- url     : https://prove2.me/submissions/64e56fff-db8b-464b-b7e0-d1ed45546dbd

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_ed.hex_b6.Thm_YmCoexistence_mul_comm_pure
import Theorems.hex_6f.hex_d4.Thm_YmCoexistence_mul_le_mul_left_pure

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [mul_comm_pure a k, mul_comm_pure b k]
  exact mul_le_mul_left_pure k h
