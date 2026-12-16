-- Prove2me | Definitions.hex_0e.hex_c6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySpatialDifference
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularitySpatialDifference
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:24.768439+00:00
-- url     : https://prove2.me/theorems/0ec66073-7dcb-589c-9d5b-3c8e5577550f
-- title:
--   Forward spatial difference quotient
-- statement:
--   For a real function $f$ on $\mathbb R$ and any real increment $h$, define
--   $$
--   D_h f(x)=\begin{cases}\dfrac{f(x+h)-f(x)}{h},&h\ne 0,\\0,&h=0.\end{cases}
--   $$
--
--   This defines the spatial increment operator for every real step, including the degenerate step, without requiring differentiability.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularitySpatialDifference.lean, lines 19-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Forward spatial difference quotient, totalized at `h = 0`. -/
def spatialDifferenceQuotient (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + h) - f x) / h
end Chemotaxis.Paper1
end
end


