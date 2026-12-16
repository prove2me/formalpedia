-- Prove2me | Definitions.hex_56.hex_b6.Def_Chemotaxis_Paper1_WavePositiveStrictMaximum
-- name    : Chemotaxis_Paper1_WavePositiveStrictMaximum
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:13.891375+00:00
-- url     : https://prove2.me/theorems/56b679b7-df17-52d9-b6e9-7d1bc23c96ac
-- title:
--   Exact identity for the positive wave normalization
-- statement:
--   If $0\le\chi<1$, the positive normalization level $M$ satisfies
--   $$
--   M^\alpha=\frac{1}{1-\chi}.
--   $$
--
--   This identity gives the exact normalization $(1-\chi)M^\alpha=1$ used in the strict maximum estimate.
-- source:
--   Chemotaxis/Paper1/WavePositiveStrictMaximum.lean, lines 45-60, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The positive normalization is the exact positive root of
`(1-chi) M^alpha = 1`. -/
theorem MChi_rpow_alpha_eq_one_div_one_sub_chi
    (p : CMParams) (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1) :
    (MChi p) ^ p.α = 1 / (1 - p.χ) := by
  let b : ℝ := 1 / (1 - p.χ)
  have hb : 0 < b := by
    dsimp [b]
    exact one_div_pos.mpr (sub_pos.mpr hχ1)
  have hα : p.α ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one p.hα)
  rw [MChi_eq_rpow_of_chi_nonneg_lt_one p hχ0 hχ1]
  change (b ^ (1 / p.α)) ^ p.α = b
  rw [← Real.rpow_mul hb.le]
  have hexp : (1 / p.α) * p.α = 1 := by
    field_simp
  rw [hexp, Real.rpow_one]
end Chemotaxis.Paper1
end
end


