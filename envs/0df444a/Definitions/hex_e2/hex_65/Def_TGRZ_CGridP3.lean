-- Prove2me | Definitions.hex_e2.hex_65.Def_TGRZ_CGridP3
-- name    : TGRZ_CGridP3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T10:52:24.912274+00:00
-- url     : https://prove2.me/theorems/e2655dbc-bcd4-59d4-89ac-60bec17e9cd9
-- title:
--   probe: tm_spec true branch
-- statement:
--   probe of tm_spec branches

import Mathlib
import Definitions.hex_12.hex_44.Def_TGRZ_CGridA0
import Definitions.hex_33.hex_d6.Def_TGRZ_CGridA2
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
namespace CGrid
example {A Lh v : ℕ} (hv : 1 ≤ v) (hL : 10 ^ 30 * Real.log v ≤ Lh) (hs : sqf v = true) :
    10 ^ 15 * (|(μ v : ℝ)| / (v * v : ℕ) * betaf ((A : ℝ) / 1000) v) ≤ tm A Lh v := by
  have hh : tm A Lh v = bup A Lh v := by unfold tm; simp [hs]
  rw [hh]
  have hμℤ : |(μ v : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  have hμ : |(μ v : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs, ← Int.cast_one]; exact_mod_cast hμℤ
  have hb0 := betaf_nonneg' ((A : ℝ) / 1000) v
  have hv2 : (0 : ℝ) < ((v * v : ℕ) : ℝ) := by
    have : 0 < v * v := Nat.mul_pos hv hv
    exact_mod_cast this
  have h1 : |(μ v : ℝ)| / (v * v : ℕ) ≤ 1 / (v * v : ℕ) := by
    rw [div_le_div_iff_of_pos_right hv2]; exact hμ
  calc 10 ^ 15 * (|(μ v : ℝ)| / (v * v : ℕ) * betaf ((A : ℝ) / 1000) v)
      ≤ 10 ^ 15 * (1 / (v * v : ℕ) * betaf ((A : ℝ) / 1000) v) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 hb0
    _ = 10 ^ 15 * (betaf ((A : ℝ) / 1000) v / (v * v : ℕ)) := by
        rw [one_div]; ring
    _ ≤ bup A Lh v := bup_spec hv hL

end CGrid
end TernaryGoldbach.Prelim


