-- Prove2me | Definitions.hex_ef.hex_57.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumCeiling
-- name    : Chemotaxis_Paper1_WholeLineChiPosEquilibriumCeiling
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:30.137844+00:00
-- url     : https://prove2.me/theorems/ef5788a7-81e4-5cdf-b9de-ccac4f9b6f66
-- title:
--   Scalar equilibrium function for the nonnegative chemotactic branch
-- statement:
--   The scalar equilibrium function is defined by
--   $$
--   F(M)=M^\alpha-\chi M^{m+\gamma-1}-1.
--   $$
--   The auxiliary evaluation is $F(1)=-\chi$, which is nonpositive when $\chi\ge0$. If $\chi\ge0$, $m+\gamma-1<\alpha$, $M\ge1$, and $1+\chi\le M^{\alpha-(m+\gamma-1)}$, then $F(M)\ge0$.
--
--   The function encodes the scalar balance that defines an equilibrium ceiling. The two auxiliary facts give the signs at $1$ and at values of $M$ satisfying the displayed size condition.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosEquilibriumCeiling.lean, lines 32-61, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The scalar equilibrium equation of the positive branch. -/
def chiPosEquilibriumEq (p : CMParams) (M : ℝ) : ℝ :=
  M ^ p.α - p.χ * M ^ (p.m + p.γ - 1) - 1
/-- At `M = 1` the equilibrium function is `-χ ≤ 0`. -/
theorem chiPosEquilibriumEq_one (p : CMParams) :
    chiPosEquilibriumEq p 1 = -p.χ := by
  unfold chiPosEquilibriumEq
  simp
/-- The equilibrium function is eventually positive in the supercritical
branch: it grows like `M ^ α` against `χ M ^ q` with `q < α`. -/
theorem chiPosEquilibriumEq_pos_of_large
    (p : CMParams) (hχ : 0 ≤ p.χ) (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM : 1 ≤ M)
    (hlarge : 1 + p.χ ≤ M ^ (p.α - (p.m + p.γ - 1))) :
    0 ≤ chiPosEquilibriumEq p M := by
  have _ := hχ
  have _ := hsuper
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM
  have hq0 : (0 : ℝ) ≤ p.m + p.γ - 1 := by linarith [p.hm, p.hγ]
  have hsplit : M ^ p.α =
      M ^ (p.m + p.γ - 1) * M ^ (p.α - (p.m + p.γ - 1)) := by
    rw [← Real.rpow_add hM0]
    congr 1
    ring
  have hq1 : (1 : ℝ) ≤ M ^ (p.m + p.γ - 1) := Real.one_le_rpow hM hq0
  unfold chiPosEquilibriumEq
  rw [hsplit]
  nlinarith [hq1, hlarge]
end Chemotaxis.Paper1
end
end


