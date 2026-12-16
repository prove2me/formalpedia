-- Prove2me | Definitions.hex_74.hex_38.Def_Chemotaxis_Paper1_WaveNegativeRotheCore
-- name    : Chemotaxis_Paper1_WaveNegativeRotheCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:43:25.30558+00:00
-- url     : https://prove2.me/theorems/743870e4-a45c-5daa-ba72-d6274e28417d
-- title:
--   Canonical barrier amplitude and local-step constants
-- statement:
--   The collection defines the negative-branch lower-barrier amplitude by
--   $$
--   D=\max\{1,D_{\min}+1\},
--   $$
--   where $D_{\min}$ is the lower-barrier threshold for chemotactic coefficient $\chi$, cap $1$, decay rate $\kappa(c)$, the negative-branch upper decay rate, exponents $m$ and $\gamma$, and speed $c$. Under $\alpha\leq m+\gamma-1$, $\chi\leq 0$, and $c>c_{\mathrm{low}}$, where $c_{\mathrm{low}}$ is the prescribed lower speed threshold, the collection also defines the global scalar data for the local Green-operator step. These data include the strict comparison gap for the lower-pinned successor.
--
--   The amplitude enforces both $D\geq 1$ and $D>D_{\min}$. The scalar data supply the constants for the local implicit step and its lower-barrier comparison.
-- source:
--   Chemotaxis/Paper1/WaveNegativeRotheCore.lean, lines 14-39, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d5.hex_67.Def_Chemotaxis_Paper1_WaveNegativeRotheParameters
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Canonical strict lower-barrier coefficient. -/
def paper1NegativeRotheD (p : CMParams) (c : ℝ) : ℝ :=
  max 1
    (paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c + 1)
/-- Canonical global Green-step constants supplied by the large-parameter
theorem, including the lower-pinned successor comparison gap. -/
noncomputable def paper1NegativeLocalStepScalars
    (p : CMParams) {c : ℝ}
    (hα : p.α ≤ p.m + p.γ - 1) (hχ : p.χ ≤ 0)
    (hc : cStarLower p < c) :
    Paper1NegativeLocalStepScalarData p c (paper1NegativeRotheD p c) :=
  Classical.choice
    (paper1NegativeLocalStepScalarData_exists p (paper1NegativeRotheD p c)
      hα hχ hc)
end Chemotaxis.Paper1
end
end


