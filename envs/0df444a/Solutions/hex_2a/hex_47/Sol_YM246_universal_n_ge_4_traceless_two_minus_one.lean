-- Prove2me | solution 1 for YM246.universal_n_ge_4_traceless_two_minus_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:42:21.872102+00:00
-- url     : https://prove2.me/submissions/93e3ca1d-a0c0-452e-bd0e-51bc1a29469c

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP
import Theorems.hex_7b.hex_35.Thm_YM246_iPairs_props

open YM246

theorem solution (N : Nat) (hN : N ≥ 4) :
    (tracelessTwoM1 N).length = N ∧
    sumRe2 (tracelessTwoM1 N) = 0 ∧
    sumIm2One (tracelessTwoM1 N) = 0 ∧
    sumIm2Sqrt3 (tracelessTwoM1 N) = 0 ∧
    sumAngle6 (tracelessTwoM1 N) % 12 = 0 ∧
    countM1 (tracelessTwoM1 N) ≥ 2 := by
  by_cases heven : N % 2 = 0
  · simp only [tracelessTwoM1, heven, ↓reduceIte]
    have hp := iPairs_props ((N - 4) / 2)
    rcases hp with ⟨hlen, hre, him1, him3, hang⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length]; omega
    · simp only [sumRe2, re2]; omega
    · simp only [sumIm2One, im2One]; omega
    · simp only [sumIm2Sqrt3, im2Sqrt3]; omega
    · simp only [sumAngle6, angle6]; omega
    · simp only [countM1]; omega
  · simp only [tracelessTwoM1, heven, ↓reduceIte]
    have hp := iPairs_props ((N - 5) / 2)
    rcases hp with ⟨hlen, hre, him1, him3, hang⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length]; omega
    · simp only [sumRe2, re2]; omega
    · simp only [sumIm2One, im2One]; omega
    · simp only [sumIm2Sqrt3, im2Sqrt3]; omega
    · simp only [sumAngle6, angle6]; omega
    · simp only [countM1]; omega
