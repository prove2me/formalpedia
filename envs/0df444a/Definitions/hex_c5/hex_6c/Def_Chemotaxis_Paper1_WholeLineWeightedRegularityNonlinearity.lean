-- Prove2me | Definitions.hex_c5.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNonlinearity
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityNonlinearity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:56:17.139928+00:00
-- url     : https://prove2.me/theorems/c56cefe1-1f48-537d-a104-0d075f07f47f
-- title:
--   Cap-weighted nonlinear flux and shifted reaction differences
-- statement:
--   For two profiles $u_2,u_1$ on $\mathbb R$, let $\mathcal E[u]$ be the frozen elliptic response, let $w_{\eta,R}$ be the cap weight, and let $\mathcal R$ be the reaction source shifted for the generator $\partial_x^2-I$. The bundle defines the differences
--   $$
--   \begin{aligned}
--   D_F&=\sqrt{w_{\eta,R}}\bigl(u_2^m\partial_x\mathcal E[u_2]-u_1^m\partial_x\mathcal E[u_1]\bigr),\\
--   D_\chi&=-\chi D_F,\\
--   D_R&=\sqrt{w_{\eta,R}}\bigl(\mathcal R[u_2]-\mathcal R[u_1]\bigr).
--   \end{aligned}
--   $$
--   The squared flux coefficient is $2(M^m\gamma M^{\gamma-1}/(1-\eta))^2+2(mM^{m-1}M^\gamma)^2$ and is independent of $R$. The squared chemotaxis coefficient is $\chi^2$ times the squared flux coefficient.
--
--   The definitions separate the weighted flux, its signed chemotactic contribution, and the shifted reaction contribution. The squared coefficients are used in the corresponding cap-weighted flux and chemotaxis estimates.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityNonlinearity.lean, lines 20-378, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_35.hex_f0.Def_Chemotaxis_Paper1_WholeLineCauchyDuhamel
import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Cap-conjugated nonlinear flux difference. -/
def capWeightedFluxDifference
    (p : CMParams) (eta R : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  capWeightSqrt eta R x *
    (u₂ x ^ p.m * deriv (frozenElliptic p u₂) x -
      u₁ x ^ p.m * deriv (frozenElliptic p u₁) x)
/-- The cap-flux constant.  It is independent of the cap radius `R`. -/
def capWeightedFluxSquareConstant
    (p : CMParams) (M eta : ℝ) : ℝ :=
  2 * (M ^ p.m * ((1 / (1 - eta)) *
      (p.γ * M ^ (p.γ - 1)))) ^ 2 +
    2 * ((p.m * M ^ (p.m - 1)) * M ^ p.γ) ^ 2
/-- Cap-conjugated chemotaxis operator difference, including `-chi`. -/
def capWeightedChemotaxisOperatorDifference
    (p : CMParams) (eta R : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-p.χ) * capWeightedFluxDifference p eta R u₂ u₁ x
def capWeightedChemotaxisOperatorSquareConstant
    (p : CMParams) (M eta : ℝ) : ℝ :=
  p.χ ^ 2 * capWeightedFluxSquareConstant p M eta
/-- Cap-conjugated source difference for the shifted generator `Delta-I`. -/
def capWeightedShiftedReactionDifference
    (p : CMParams) (eta R : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  capWeightSqrt eta R x *
    (wholeLineCauchyShiftedReaction p u₂ x -
      wholeLineCauchyShiftedReaction p u₁ x)
end Chemotaxis.Paper1
end
end


