-- Prove2me | solution 1 for GaussianSymplecticCore.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:33:50.712055+00:00
-- url     : https://prove2.me/submissions/d1581efe-4c10-4dc8-ad2b-eef5434dfb3c

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem solution (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -z := by omega
    have h3 := Int.mul_nonneg h2 h2
    rw [Int.neg_mul_neg] at h3
    exact h3
