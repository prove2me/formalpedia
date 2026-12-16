-- Prove2me | Definitions.hex_b6.hex_47.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPicard
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityPicard
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:10:06.137109+00:00
-- url     : https://prove2.me/theorems/b64733b1-10fc-58f3-a718-e1c879028846
-- title:
--   Picard iterates from a reference trajectory
-- statement:
--   For a truncation level $M\ge0$, a time horizon $T\ge0$, and a whole-line bounded uniformly continuous initial datum $u_0$, let $\mathcal M_{u_0}$ be the globally truncated mild map on trajectories of bounded uniformly continuous profiles on $[0,T]$. Given any reference trajectory $W$ in this space, the bundle defines
--   $$
--   W_n=\mathcal M_{u_0}^{\,n}(W),\qquad n\in\mathbb N,
--   $$
--   where the exponent denotes iteration and $W_0=W$.
--
--   This definition gives the successive approximations used to compare the mild evolution with a chosen reference trajectory, in particular a translated traveling wave.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityPicard.lean, lines 12-19, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_93.hex_ca.Def_Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Picard iterates of the canonical globally truncated BUC mild map,
started from an arbitrary reference trajectory (in the application, the
translated traveling-wave trajectory). -/
def wholeLineCauchyBUCMildPicardFrom
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T) (n : ℕ) :
    WholeLineBUCTrajectory T :=
  (wholeLineCauchyBUCMildMap p hM hT u₀)^[n] W
end Chemotaxis.Paper1
end
end


