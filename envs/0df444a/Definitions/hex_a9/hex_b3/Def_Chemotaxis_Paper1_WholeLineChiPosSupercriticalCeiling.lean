-- Prove2me | Definitions.hex_a9.hex_b3.Def_Chemotaxis_Paper1_WholeLineChiPosSupercriticalCeiling
-- name    : Chemotaxis_Paper1_WholeLineChiPosSupercriticalCeiling
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:50.561461+00:00
-- url     : https://prove2.me/theorems/a9b3a64b-c8c6-5249-bde6-f9397884ec0c
-- title:
--   Supercritical ceiling rate and effective reaction
-- statement:
--   The parameter-only ceiling rate and the worst-case scalar reaction are defined by
--   $$
--   d=\alpha-(m+\gamma-1),\qquad F(s)=\chi s^{m+\gamma}+s(1-s^\alpha).
--   $$
--   If $m+\gamma-1<\alpha$, the parameter ceiling $M_*$ satisfies $1\le M_*$. Under the same strict exponent inequality and the additional restriction $\chi\ge0$, every $M\ge M_*$ satisfies
--   $$
--   1+\chi\le M^d.
--   $$
--
--   The threshold inequality supplies the scalar margin for the supercritical ceiling relaxation rate. The effective reaction specifies the scalar field used in that ceiling comparison.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosSupercriticalCeiling.lean, lines 28-74, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Definitions.hex_d3.hex_f1.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalBounds
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The parameter-only relaxation rate of the supercritical ceiling. -/
def wholeLineCauchyChiPosSupercriticalRate (p : CMParams) : ℝ :=
  p.α - (p.m + p.γ - 1)
/-- The explicit supercritical parameter threshold is at least one. -/
theorem one_le_wholeLineCauchyParameterCeiling_of_supercritical
    (p : CMParams) (hsuper : p.m + p.γ - 1 < p.α) :
    1 ≤ wholeLineCauchyParameterCeiling p := by
  unfold wholeLineCauchyParameterCeiling
  rw [if_pos hsuper]
  exact le_max_left _ _
/-- Above the explicit threshold the `d`-power exceeds `1 + χ`.  This is the
scalar margin that pays for the relaxation rate. -/
theorem wholeLineCauchyParameterCeiling_pow_gap_of_supercritical
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM : wholeLineCauchyParameterCeiling p ≤ M) :
    1 + p.χ ≤ M ^ (p.α - (p.m + p.γ - 1)) := by
  have hd : 0 < p.α - (p.m + p.γ - 1) := by linarith
  have hbase : (0 : ℝ) ≤ 1 + max p.χ 0 := by positivity
  have hthreshold :
      max 1 ((1 + max p.χ 0) ^ (1 / (p.α - (p.m + p.γ - 1)))) ≤ M := by
    have := hM
    unfold wholeLineCauchyParameterCeiling at this
    rwa [if_pos hsuper] at this
  have hrootM : (1 + max p.χ 0) ^ (1 / (p.α - (p.m + p.γ - 1))) ≤ M :=
    (le_max_right _ _).trans hthreshold
  have hroot :
      ((1 + max p.χ 0) ^ (1 / (p.α - (p.m + p.γ - 1)))) ^
          (p.α - (p.m + p.γ - 1)) = 1 + max p.χ 0 := by
    rw [one_div, Real.rpow_inv_rpow hbase hd.ne']
  have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hrootM hd.le
  rw [hroot] at hstep
  simpa [max_eq_left hχ] using hstep
/-- The supercritical worst-case field, `F(s) = χ s^{m+γ} + s(1 - s^α)`. -/
def supercriticalEffectiveReaction (p : CMParams) (s : ℝ) : ℝ :=
  p.χ * s ^ (p.m + p.γ) + reactionFun p.α s
end Chemotaxis.Paper1
end
end


