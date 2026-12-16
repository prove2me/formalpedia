-- Prove2me | Definitions.hex_1a.hex_f4.Def_Chemotaxis_Paper1_WaveBarrierEstimates
-- name    : Chemotaxis_Paper1_WaveBarrierEstimates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:09.412393+00:00
-- url     : https://prove2.me/theorems/1af4ac31-67f6-5623-aba8-0bb648a9476f
-- title:
--   Positive-sensitivity upper-barrier contact conditions and tail endpoint
-- statement:
--   For parameters $p$ and speed $c$, let $M$ be the prescribed constant ceiling and $\kappa(c)$ the wave decay rate. The upper barrier and right-tail endpoint are
--   $$
--   \overline U(x)=\min\{M,e^{-\kappa(c)x}\},\qquad \beta_+(p,c)=\min\left\{(1+\alpha)\kappa(c),\,m\kappa(c)+\tfrac12,\,1\right\}.
--   $$
--   The contact conditions require separate local contradictions for contact with the constant branch where it is strictly lower, with the exponential branch where it is strictly lower, and at the interface where the two values coincide.
--
--   The contact conditions isolate the three cases needed for the upper-barrier comparison. The endpoint gives the cap for the positive-branch right-tail exponent interval.
-- source:
--   Chemotaxis/Paper1/WaveBarrierEstimates.lean, lines 47-110, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
noncomputable section
/-- Local no-contact facts for the nonsmooth canonical positive upper barrier.

The barrier `upperBarrier (kappa c) (MChi p)` is the minimum of the constant
branch `MChi p` and the exponential branch `exp (-(kappa c) * x)`.  This record
keeps the real analytic work local: rule out contact on each smooth branch and
at the interface. -/
structure PositiveUpperBarrierContactContradictions
    (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop where
  const_branch :
    ∀ x, MChi p < Real.exp (-(kappa c) * x) →
      U x = MChi p → False
  exp_branch :
    ∀ x, Real.exp (-(kappa c) * x) < MChi p →
      U x = Real.exp (-(kappa c) * x) → False
  interface :
    ∀ x, Real.exp (-(kappa c) * x) = MChi p →
      U x = MChi p → False
/-- The positive branch cap appearing in the Paper1 right-tail interval. -/
def positiveBranchTailCap (p : CMParams) (c : ℝ) : ℝ :=
  min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1)
end
end Chemotaxis.Paper1
end


