-- Prove2me | solution 1 for N4Code.lin_lambda_diff_one_column
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:02.025039+00:00
-- url     : https://prove2.me/submissions/1b21ec91-eed1-43c7-890b-0399b4feeed1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_24.hex_6d.Thm_N4Code_lin_sum_Y3_pow
import Theorems.hex_20.hex_76.Thm_N4Code_lin_sum_Y5_pow
import Theorems.hex_79.hex_0f.Thm_N4Code_lin_sum_Y3_weight_diff
import Theorems.hex_e2.hex_8f.Thm_N4Code_lin_sum_Y5_weight_diff
import Theorems.hex_b6.hex_39.Thm_N4Code_lin_lambda_diff_y3y5

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      lambda C' ε - lambda C ε =
        ((1 - ε) ^ n / 4) * (1 - ε / (1 - ε)) *
          ∑ d ∈ Finset.Icc 1 n,
            ((linAlpha3 C t d : ℝ) - (linAlpha5 C t (d - 1) : ℝ)) *
              (ε / (1 - ε)) ^ (d - 1) := by
  intro ε hε0 hε1
  rw [lin_lambda_diff_y3y5 C C' t hcol hcol' hsame ε]
  rw [lin_sum_Y3_weight_diff C C' t hcol hcol' hsame ε hε0 hε1,
      lin_sum_Y5_weight_diff C C' t hcol hcol' hsame ε hε0 hε1]
  rw [lin_sum_Y3_pow C C' t hcol hcol' hsame (ε / (1 - ε)),
      lin_sum_Y5_pow C C' t hcol hcol' hsame (ε / (1 - ε))]
  have hsum :
      (∑ d ∈ Finset.Icc 1 n, (linAlpha3 C t d : ℝ) * (ε / (1 - ε)) ^ (d - 1)) -
        ∑ d ∈ Finset.Icc 1 n, (linAlpha5 C t (d - 1) : ℝ) * (ε / (1 - ε)) ^ (d - 1) =
      ∑ d ∈ Finset.Icc 1 n,
        ((linAlpha3 C t d : ℝ) - (linAlpha5 C t (d - 1) : ℝ)) * (ε / (1 - ε)) ^ (d - 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [← hsum]
  ring
end N4Code
