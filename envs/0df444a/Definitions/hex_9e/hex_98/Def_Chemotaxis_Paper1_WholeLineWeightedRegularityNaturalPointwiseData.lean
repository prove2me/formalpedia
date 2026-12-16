-- Prove2me | Definitions.hex_9e.hex_98.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNaturalPointwiseData
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityNaturalPointwiseData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:58:13.912458+00:00
-- url     : https://prove2.me/theorems/9e98094a-33ab-5483-a394-19b5aa51228b
-- title:
--   Time-clamped generator forcing and its exponential conjugation
-- statement:
--   For $M\ge0$, $T\ge0$, a whole-line trajectory of bounded uniformly continuous profiles on $[0,T]$, two real-valued spatial reference profiles, and a real speed $c$, let $F$ denote the canonical raw generator forcing. For real endpoints $a\le b$, define the clamped raw source and its weighted counterpart by
--   $$
--   F_{[a,b]}(s,x)=F(\min\{b,\max\{a,s\}\},x),\qquad F_{\eta,[a,b]}(s,x)=e^{\eta x}F_{[a,b]}(s,x).
--   $$
--   These definitions apply at all real $s$ and $x$.
--
--   The pair specifies the raw and exponentially conjugated pointwise forcings with the same time argument projected onto the closed window.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityNaturalPointwiseData.lean, lines 241-259, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical raw generator source with its time variable clamped to a
closed positive window. -/
def canonicalGeneratorForcingRawPositiveWindowClamped
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (Traj : WholeLineBUCTrajectory T) (U V : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) (s x : ℝ) : ℝ :=
  canonicalGeneratorForcingRaw p c hM hT Traj U V
    (Set.projIcc a b hab s) x
/-- Exact exponential conjugation of the clamped canonical raw source. -/
def weightedGeneratorForcingPositiveWindowClamped
    (p : CMParams) (eta c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (Traj : WholeLineBUCTrajectory T) (U V : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) (s x : ℝ) : ℝ :=
  Real.exp (eta * x) *
    canonicalGeneratorForcingRawPositiveWindowClamped
      p c hM hT Traj U V hab s x
end Chemotaxis.Paper1
end
end


