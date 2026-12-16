-- Prove2me | Definitions.hex_03.hex_37.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientDuhamelHolder
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientDuhamelHolder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:11.156714+00:00
-- url     : https://prove2.me/theorems/0337bfde-b035-5b69-8494-273c73fccb3d
-- title:
--   Horizon Constants for Weighted Heat Gradient Estimates
-- statement:
--   For real weight $\eta$, speed $c$, and horizon parameter $H$, define the coefficient for the exact-weight heat-gradient estimate and the coefficient for the positive-lag time-difference estimate by
--   $$
--   C_1=\frac{e^{|\eta^2-c\eta|H}}{\sqrt{\pi}},\qquad
--   C_2=C_1 C_{\mathrm{gen}}\left(\frac12\right)^{-1/2}\left(\frac12\right)^{-1},
--   $$
--   where $C_{\mathrm{gen}}$ is the weighted moving heat generator coefficient for the same parameters.
--
--   The first coefficient factors out the $r^{-1/2}$ singularity in the gradient estimate at positive lag $r$. The second collects the horizon-dependent factors in the estimate for differences between positive-lag heat gradients.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityHeatGradientDuhamelHolder.lean, lines 22-38, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A horizon-uniform coefficient for the exact-weight heat-gradient
`r^(-1/2)` estimate. -/
def weightedMovingHeatGradientHorizonConst (eta c H : ℝ) : ℝ :=
  Real.exp (|eta ^ 2 - c * eta| * H) / Real.sqrt Real.pi
/-- A horizon-uniform coefficient for the positive-lag time difference of
the weighted heat gradient. -/
def weightedMovingHeatGradientTimeHorizonConst (eta c H : ℝ) : ℝ :=
  weightedMovingHeatGradientHorizonConst eta c H *
    weightedMovingHeatGeneratorHorizonConst eta c H *
    (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(1 : ℝ))
end Chemotaxis.Paper1
end
end


