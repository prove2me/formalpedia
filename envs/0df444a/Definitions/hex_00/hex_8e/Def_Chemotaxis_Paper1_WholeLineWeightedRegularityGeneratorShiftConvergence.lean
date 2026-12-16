-- Prove2me | Definitions.hex_00.hex_8e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorShiftConvergence
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorShiftConvergence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:33:50.237594+00:00
-- url     : https://prove2.me/theorems/008e9f93-539c-5e91-a241-ff3a4f40e733
-- title:
--   Full generator expression for a mild restart
-- statement:
--   Let $S_{\eta,c}(r)$ denote the exponentially conjugated moving heat semigroup on $L^2(\mathbb R)$ and $G_{\eta,c}(r)$ its generator action after propagation through time $r$. For real $\eta,c,a,t$, datum $Z_0\in L^2(\mathbb R)$, and forcing $F$ from $\mathbb R$ into $L^2(\mathbb R)$, the full generator expression is defined by
--   $$
--   G_{\eta,c}(t-a)Z_0+\int_0^{t-a}G_{\eta,c}(r)\bigl(F(t-r)-F(t)\bigr)\,dr+\bigl(S_{\eta,c}(t-a)-I\bigr)F(t).
--   $$
--
--   For a positive-time mild restart, this expression separates the propagated datum, the variation of the forcing from its terminal value, and the semigroup contribution of that terminal value.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGeneratorShiftConvergence.lean, lines 34-41, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The explicit full-generator value of a positive-time mild restart. -/
def weightedMovingHeatFullGeneratorValue
    (eta c a t : ℝ) (Z₀ : WholeLineRealL2)
    (F : ℝ → WholeLineRealL2) : WholeLineRealL2 :=
  weightedMovingHeatL2Generator eta c (t - a) Z₀ +
    ((∫ r in (0 : ℝ)..t - a,
        weightedMovingHeatL2Generator eta c r (F (t - r) - F t)) +
      (weightedMovingHeatL2Semigroup eta c (t - a) - 1) (F t))
end Chemotaxis.Paper1
end
end


