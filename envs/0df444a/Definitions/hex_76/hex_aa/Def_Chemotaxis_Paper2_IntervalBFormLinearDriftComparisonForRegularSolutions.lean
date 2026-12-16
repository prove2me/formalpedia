-- Prove2me | Definitions.hex_76.hex_aa.Def_Chemotaxis_Paper2_IntervalBFormLinearDriftComparisonForRegularSolutions
-- name    : Chemotaxis_Paper2_IntervalBFormLinearDriftComparisonForRegularSolutions
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:26.924081+00:00
-- url     : https://prove2.me/theorems/76aaf08d-f4cc-5c1c-8035-4f806a85cd08
-- title:
--   Exponential difference and quadratic perturbation for Neumann comparison
-- statement:
--   For real parameters $\lambda$ and $\varepsilon$ and functions $w$ and $u$ of real time and space variables, the definitions introduce a spatial quadratic, an exponentially weighted difference, and its perturbation.
--
--   $$
--   \begin{aligned}
--   b(x)&=x(1-x),\\
--   d(t,x)&=e^{-\lambda t}\bigl(w(t,x)-u(t,x)\bigr),\\
--   d_\varepsilon(t,x)&=d(t,x)+\varepsilon b(x)-2\varepsilon.
--   \end{aligned}
--   $$
--
--   The weighted difference is the comparison quantity. The quadratic term adjusts its endpoint slopes for the Neumann comparison, while the constant offset shifts its value without changing those slopes.
-- source:
--   Chemotaxis/Paper2/IntervalBFormLinearDriftComparisonForRegularSolutions.lean, lines 21-28, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
namespace NeumannLinearDriftComparisonForRegularSolutions
def intervalBump (x : ℝ) : ℝ := x * (1 - x)
end NeumannLinearDriftComparisonForRegularSolutions
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end

section
open Set Filter Topology
open scoped Topology
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
namespace NeumannLinearDriftComparisonForRegularSolutions
def driftExpDiff (lam : ℝ) (w u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => Real.exp (-(lam * t)) * (w t x - u t x)
def driftComparisonPerturb
    (lam ε : ℝ) (w u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => driftExpDiff lam w u t x + ε * intervalBump x - 2 * ε
end NeumannLinearDriftComparisonForRegularSolutions
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


