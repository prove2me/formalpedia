-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm23_petz_radicand_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:41:20.779692+00:00
-- url     : https://prove2.me/submissions/4308d5c9-21d4-4d7d-a404-7bcbf8e3c188

import Theorems.hex_b8.hex_67.Thm_FrechetJordanPetzMlsi_int_sq_nonneg

open FrechetJordanPetzMlsi

theorem solution (g d1 d2 w1 w2 : Int)
    (hd1 : 0 <= d1) (hd12 : d1 <= d2) (hd2g : d2 < g) (hw1 : 0 <= w1) (hw12 : w1 <= w2) :
    let den1 := g * g - d1 * d1
    let den2 := g * g - d2 * d2
    (den1 >= den2) /\ (den2 > 0) /\
    (d2 * d2 * (den2 + w2 * w2) * den1 >= d1 * d1 * (den1 + w1 * w1) * den2) := by
  have hd1sq_le : d1 * d1 <= d2 * d2 := Int.mul_le_mul hd12 hd12 hd1 (by omega)
  have hgpos : g > 0 := by omega
  have hd2_lt_g : d2 * d2 < g * g := by
    have hdiff : g - d2 > 0 := by omega
    have hsum : g + d2 > 0 := by omega
    have hp : (g - d2) * (g + d2) > 0 := Int.mul_pos hdiff hsum
    have heq : (g - d2) * (g + d2) = g * g - d2 * d2 := by grind
    omega
  have hden2 : g * g - d2 * d2 > 0 := by omega
  have hden1_ge : g * g - d1 * d1 >= g * g - d2 * d2 := by omega
  have hw_le : w1 * w1 <= w2 * w2 := Int.mul_le_mul hw12 hw12 hw1 (by omega)
  have hw1sq : 0 <= w1 * w1 := int_sq_nonneg w1
  have hd1sq : 0 <= d1 * d1 := int_sq_nonneg d1
  have hd2sq : 0 <= d2 * d2 := int_sq_nonneg d2
  -- Step 1: d2^2 * den2 * den1 >= d1^2 * den1 * den2
  have hden12 : (g * g - d2 * d2) * (g * g - d1 * d1) >= 0 := Int.mul_nonneg (by omega) (by omega)
  have hp1 : d2 * d2 * ((g * g - d2 * d2) * (g * g - d1 * d1))
           >= d1 * d1 * ((g * g - d2 * d2) * (g * g - d1 * d1)) :=
    Int.mul_le_mul_of_nonneg_right hd1sq_le hden12
  -- Step 2: d2^2 * w2^2 * den1 >= d1^2 * w1^2 * den2
  have hdw : d1 * d1 * (w1 * w1) <= d2 * d2 * (w2 * w2) :=
    Int.mul_le_mul hd1sq_le hw_le hw1sq hd2sq
  have hp2 : d1 * d1 * (w1 * w1) * (g * g - d2 * d2) <= d2 * d2 * (w2 * w2) * (g * g - d1 * d1) :=
    Int.mul_le_mul hdw hden1_ge (by omega) (Int.mul_nonneg hd2sq (int_sq_nonneg w2))
  have hexp1 : d2 * d2 * ((g * g - d2 * d2) + w2 * w2) * (g * g - d1 * d1)
      = d2 * d2 * ((g * g - d2 * d2) * (g * g - d1 * d1)) + d2 * d2 * (w2 * w2) * (g * g - d1 * d1) := by grind
  have hexp2 : d1 * d1 * ((g * g - d1 * d1) + w1 * w1) * (g * g - d2 * d2)
      = d1 * d1 * ((g * g - d2 * d2) * (g * g - d1 * d1)) + d1 * d1 * (w1 * w1) * (g * g - d2 * d2) := by grind
  refine ⟨hden1_ge, hden2, by omega⟩
