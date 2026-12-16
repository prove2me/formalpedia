-- Prove2me | Definitions.hex_96.hex_61.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveRestartDQ
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveRestartDQ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:43:06.350875+00:00
-- url     : https://prove2.me/theorems/96617893-4a04-5d2b-bf86-58630b891dc3
-- title:
--   Co-moving flux and reaction source profiles
-- statement:
--   For $M\ge0$, $T\ge0$, a real speed $c$, and a whole-line trajectory of bounded uniformly continuous profiles on $[0,T]$, let $F(s)$ and $R(s)$ denote its flux and reaction source profiles. For each real $s$, their co-moving versions are the bounded uniformly continuous functions defined by
--   $$
--   F_c(s)(x)=F(s)(x+cs),\qquad R_c(s)(x)=R(s)(x+cs),\qquad x\in\mathbb R.
--   $$
--
--   These translations put the flux and reaction sources in the moving spatial coordinate used for difference quotients of positive-time restarts.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityPositiveRestartDQ.lean, lines 101-112, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_2e.Def_Chemotaxis_Paper1_WholeLineCauchyBUCDuhamel
import Definitions.hex_be.hex_3d.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTranslate
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
def wholeLineCauchyCoMovingFluxSourceBUC
    (p : CMParams) (c : ℝ) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (s : ℝ) : WholeLineBUC :=
  wholeLineBUCTranslate (c * s)
    (wholeLineCauchyFluxSourceTrajectory p hM hT U s)
def wholeLineCauchyCoMovingReactionSourceBUC
    (p : CMParams) (c : ℝ) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (s : ℝ) : WholeLineBUC :=
  wholeLineBUCTranslate (c * s)
    (wholeLineCauchyReactionSourceTrajectory p hM hT U s)
end Chemotaxis.Paper1
end
end


