-- Prove2me | solution 1 for ProperDelayMajorization.prefixSum_mono_depth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:17:21.106431+00:00
-- url     : https://prove2.me/submissions/62c58dde-5ee7-4ebc-94b6-b0230b15a127

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
import Theorems.hex_d0.hex_8e.Thm_ProperDelayMajorization_prefixSum_nonneg

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution {r1 r2 : Nat} (hr : r1 ≤ r2) (xs : List Int)
    (h : AllNonneg xs) : prefixSum r1 xs ≤ prefixSum r2 xs := by
  induction r1 generalizing r2 xs with
  | zero =>
    simp only [prefixSum]
    exact prefixSum_nonneg r2 xs h
  | succ r1 ih =>
    cases r2 with
    | zero => omega
    | succ r2 =>
      cases xs with
      | nil => simp [prefixSum]
      | cons a as =>
        simp only [prefixSum]
        have hsub := ih (Nat.le_of_succ_le_succ hr) as (fun y hy => h y (List.mem_cons_of_mem a hy))
        omega
