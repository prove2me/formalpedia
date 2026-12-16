-- Prove2me | Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityMild
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:11:54.624906+00:00
-- url     : https://prove2.me/theorems/7de69558-86ee-5e60-baee-ff988850c9b4
-- title:
--   Co-moving truncated sources and the cap-weighted Volterra kernel
-- statement:
--   For two bounded uniformly continuous profiles on $\mathbb R$, the raw chemotactic source is $-\chi$ times the difference of their truncated fluxes at $x+cs$. The raw shifted reaction source is the difference of their truncated shifted reactions at the same point. Multiplication by the square root of the spatial cap weight defines the corresponding weighted sources. For a finite time horizon $T$, write $G_T=\exp((\eta^2+|c|\eta)T)$ for the common growth bound for the two exponential tilts. With $L_\alpha(M)$ the reaction Lipschitz constant and $C_\chi$ the squared cap-weighted chemotaxis coefficient, the regular and inverse square root coefficients are
--   $$
--   A=2G_T\bigl(1+L_\alpha(M)+\eta\sqrt{C_\chi}\bigr),\qquad B=2G_T\frac{2}{\sqrt{4\pi}}\sqrt{C_\chi}.
--   $$
--
--   The source differences specify the inputs to the co-moving mild comparison. The two coefficients specify the regular and inverse square root terms of the Volterra kernel used in the cap-weighted Picard estimate.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityMild.lean, lines 259-694, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_48.hex_42.Def_Chemotaxis_Paper1_WholeLineCauchyTruncation
import Definitions.hex_c5.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNonlinearity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Co-moving cap-conjugated chemotaxis source difference for two BUC
profiles. -/
def capWeightedCoMovingTruncatedChemotaxisDifference
    (p : CMParams) (M eta R c s : ℝ)
    (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  capWeightSqrt eta R x * (-p.χ) *
    (wholeLineCauchyTruncatedFlux p M u₂ (x + c * s) -
      wholeLineCauchyTruncatedFlux p M u₁ (x + c * s))
/-- Co-moving cap-conjugated shifted-reaction source difference. -/
def capWeightedCoMovingTruncatedReactionDifference
    (p : CMParams) (M eta R c s : ℝ)
    (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  capWeightSqrt eta R x *
    (wholeLineCauchyTruncatedReaction p M u₂ (x + c * s) -
      wholeLineCauchyTruncatedReaction p M u₁ (x + c * s))
/-- The raw co-moving chemotaxis source difference, including `-chi` but
before multiplication by the square root of the cap. -/
def coMovingTruncatedChemotaxisDifference
    (p : CMParams) (M c s : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-p.χ) *
    (wholeLineCauchyTruncatedFlux p M u₂ (x + c * s) -
      wholeLineCauchyTruncatedFlux p M u₁ (x + c * s))
/-- The raw co-moving shifted-reaction source difference. -/
def coMovingTruncatedReactionDifference
    (p : CMParams) (M c s : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  wholeLineCauchyTruncatedReaction p M u₂ (x + c * s) -
    wholeLineCauchyTruncatedReaction p M u₁ (x + c * s)
/-- A common bound for the two exponential tilts on a finite time window. -/
def capMildGrowthBound (eta c T : ℝ) : ℝ :=
  Real.exp ((eta ^ 2 + |c| * eta) * T)
/-- Regular part of the cap-Picard Volterra kernel. -/
def capMildKernelConstant (p : CMParams) (M eta c T : ℝ) : ℝ :=
  2 * capMildGrowthBound eta c T * (1 + reactionLip p.α M) +
    2 * capMildGrowthBound eta c T * eta *
      Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta)
/-- Inverse-square-root coefficient of the cap-Picard Volterra kernel. -/
def capMildKernelInvSqrtConstant
    (p : CMParams) (M eta c T : ℝ) : ℝ :=
  2 * capMildGrowthBound eta c T *
    (2 / Real.sqrt (4 * Real.pi)) *
      Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta)
end Chemotaxis.Paper1
end
end


