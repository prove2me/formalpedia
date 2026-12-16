-- Prove2me | Definitions.hex_36.hex_71.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualHistory
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityActualHistory
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:43:12.609095+00:00
-- url     : https://prove2.me/theorems/3671d923-8588-58e9-830f-e9c4c3eb1e9e
-- title:
--   Scalar cap-weighted chemotaxis and reaction histories
-- statement:
--   Let $M\ge0$ be the truncation level and $T\ge0$ the trajectory horizon. For two $BUC(\mathbb R)$ trajectories $U_2,U_1$ on $[0,T]$, use their constant-endpoint extensions to form the truncated chemotaxis and reaction differences $\Delta F_s$ and $\Delta G_s$ in the frame moving at speed $c$, in the order $U_2$ minus $U_1$. If $w$ is the square root of the cap with parameters $\eta,R$, the scalar history slices are
--   $$
--   H_F(t,s,x)=w(x)\bigl[S_c^{\nabla}(t-s)\Delta F_s\bigr](x),\qquad H_G(t,s,x)=w(x)\bigl[S_c(t-s)\Delta G_s\bigr](x).
--   $$
--   Here $S_c^{\nabla}$ and $S_c$ are the moving-frame heat-gradient and heat operators. The definitions take $\eta,R,c,t,s,x\in\mathbb R$ without imposing $s<t$.
--
--   These slices specify the pointwise chemotaxis and reaction terms used in a cap-weighted comparison of Picard trajectories.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityActualHistory.lean, lines 13-33, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_2e.Def_Chemotaxis_Paper1_WholeLineCauchyBUCDuhamel
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap-conjugated chemotaxis slice in a moving-frame Picard comparison. -/
def capWeightedPicardChemotaxisHistoryRaw
    (p : CMParams) {M T : ℝ} (_hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (U₂ U₁ : WholeLineBUCTrajectory T)
    (t s x : ℝ) : ℝ :=
  capWeightSqrt eta R x *
    movingFrameHeatGradOp c (t - s)
      (coMovingTruncatedChemotaxisDifference p M c s
        (wholeLineBUCTrajectoryExtend hT U₂ s).1
        (wholeLineBUCTrajectoryExtend hT U₁ s).1) x
/-- The cap-conjugated reaction slice in the same comparison. -/
def capWeightedPicardReactionHistoryRaw
    (p : CMParams) {M T : ℝ} (_hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (U₂ U₁ : WholeLineBUCTrajectory T)
    (t s x : ℝ) : ℝ :=
  capWeightSqrt eta R x *
    movingFrameHeatOp c (t - s)
      (coMovingTruncatedReactionDifference p M c s
        (wholeLineBUCTrajectoryExtend hT U₂ s).1
        (wholeLineBUCTrajectoryExtend hT U₁ s).1) x
end Chemotaxis.Paper1
end
end


