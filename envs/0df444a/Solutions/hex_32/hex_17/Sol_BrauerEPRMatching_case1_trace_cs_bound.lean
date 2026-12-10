-- Prove2me | solution 1 for BrauerEPRMatching.case1_trace_cs_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:56:59.357222+00:00
-- url     : https://prove2.me/submissions/9540772c-b56a-42dc-8fb3-210f20e960e0

import Theorems.hex_ca.hex_36.Thm_BrauerEPRMatching_int_sq_nonneg

open BrauerEPRMatching

theorem solution (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcomm : b * a = a * b := Int.mul_comm b a
  omega
