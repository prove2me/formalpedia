-- Prove2me | solution 1 for HuKim2026AlternatingSum.avgInv_X_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:54:48.153091+00:00
-- url     : https://prove2.me/submissions/9f926418-97aa-4fb5-96bf-4e346e3fd990

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

open HuKim2026AlternatingSum Polynomial Finset Filter Topology

theorem solution : avgInv (X ^ 3) = X ^ 3 - C (3 / 2) * X ^ 2 + C (1 / 4) := by
  have hd : ((X : ℚ[X]) ^ 3).natDegree = 3 := natDegree_X_pow 3
  have h1 : delta ((X : ℚ[X]) ^ 3) = 3 * X ^ 2 + 3 * X + 1 := by
    simp only [delta, shift, pow_comp, X_comp]; ring
  have h2 : delta (3 * X ^ 2 + 3 * X + 1 : ℚ[X]) = 6 * X + 6 := by
    simp only [delta, shift, add_comp, mul_comp, pow_comp, X_comp, one_comp, natCast_comp, ofNat_comp]; ring
  have h3 : delta (6 * X + 6 : ℚ[X]) = 6 := by
    simp only [delta, shift, add_comp, mul_comp, X_comp, ofNat_comp]; ring
  have h4 : delta (6 : ℚ[X]) = 0 := by
    simp only [delta, shift, ofNat_comp]; ring
  simp only [avgInv, hd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Function.iterate_zero, Function.iterate_succ, Function.comp, id, h1, h2, h3, h4]
  apply Polynomial.funext
  intro x
  simp
  ring

