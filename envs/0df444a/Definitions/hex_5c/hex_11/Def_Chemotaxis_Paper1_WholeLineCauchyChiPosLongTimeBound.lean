-- Prove2me | Definitions.hex_5c.hex_11.Def_Chemotaxis_Paper1_WholeLineCauchyChiPosLongTimeBound
-- name    : Chemotaxis_Paper1_WholeLineCauchyChiPosLongTimeBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:27:27.014529+00:00
-- url     : https://prove2.me/theorems/5c11b75a-32ee-5992-abc8-4eea7a5e0602
-- title:
--   Relaxing ceiling and discrete barrier levels for positive chemotaxis
-- statement:
--   For $\chi>0$, let $M_\chi$ denote the reference ceiling and let $\alpha$ be the logistic exponent. For real $C$ and $t$, the relaxing ceiling is defined by
--   $$
--   B_C(t)=M_\chi+(C-M_\chi)e^{-\alpha t}.
--   $$
--   The bundle also defines the effective reaction Lipschitz coefficient $1+(\alpha+1)A^\alpha$ for the population interval $[0,A]$ and the discrete ceiling $B_C(n\delta)$ for $n\in\mathbb N$, where $\delta$ is the step associated with the initial datum.
--
--   These definitions specify the exponential profile starting at $C$, its values at the successive segment start times, and the coefficient used to control reaction differences on a bounded population interval. They do not assert a population comparison with the profile.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyChiPosLongTimeBound.lean, lines 27-710, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fa.hex_3d.Def_Chemotaxis_Paper1_WholeLineCauchyCanonicalSegments
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The χ>0 relaxing ceiling: decays exponentially from C to MChi at rate α. -/
def wholeLineCauchyChiPosCeiling (p : CMParams) (C t : ℝ) : ℝ :=
  MChi p + (C - MChi p) * Real.exp (-p.α * t)
/-- The effective reaction Lipschitz constant on [0, A]. -/
def effectiveReactionLip (p : CMParams) (A : ℝ) : ℝ :=
  1 + (p.α + 1) * A ^ p.α
/-- The step ceiling for the χ>0 relaxing barrier. -/
def wholeLineCauchyStepChiPosCeiling
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) : ℝ :=
  wholeLineCauchyChiPosCeiling p C
    ((n : ℝ) * wholeLineCauchyGlobalStep p u₀)
end Chemotaxis.Paper1
end
end


