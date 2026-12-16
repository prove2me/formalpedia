-- Prove2me | Definitions.hex_b1.hex_8a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTimeHolder
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTimeHolder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:32.743638+00:00
-- url     : https://prove2.me/theorems/b18a6e51-70a8-53f7-9e0b-baefce0dafd0
-- title:
--   Coefficient for square-root time regularity
-- statement:
--   For chemotaxis parameters $\chi,m,\gamma,\alpha$ and real inputs $M,B$, define
--   $$
--   C_{1/2}=M+2B+2|\chi|\left(\frac{2}{\sqrt{4\pi}}M^mM^\gamma\right)+\bigl(M+M(1+M^\alpha)\bigr).
--   $$
--
--   This is the coefficient used in the supremum-norm time Hölder estimate of exponent $1/2$, once a common spatial derivative bound $B$ on a positive-time window has been obtained.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityBUCTimeHolder.lean, lines 140-147, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Coefficient selected after the common positive-window spatial derivative
bound has been produced. -/
def wholeLineCauchyBUCTimeSqrtConst
    (p : CMParams) (M B : ℝ) : ℝ :=
  M + 2 * B +
    2 * |p.χ| *
      ((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) +
    (M + M * (1 + M ^ p.α))
end Chemotaxis.Paper1
end
end


