-- Prove2me | Definitions.hex_b8.hex_1b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedSourceDQ
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedSourceDQ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:10:02.482687+00:00
-- url     : https://prove2.me/theorems/b81b9191-9a6a-5aa8-8a83-aa94c6fbcea4
-- title:
--   Energy coefficients for raw matched source quotients
-- statement:
--   Let $A$ and $B$ be the quotient and value energy coefficients of the matched flux estimate, and let $F$ be the radius-independent squared cap flux coefficient. Let $S$ and $V$ be the spatial quotient and value coefficients of the shifted reaction estimate, and let $L_\alpha(M)$ be the reaction Lipschitz constant at level $M$. With $\eta$ the weight exponent, the raw-source coefficients are
--   $$
--   \begin{aligned}
--   A_{\mathrm f}&=4A, & B_{\mathrm f}&=4\eta^2A+2B+2\eta^2F,\\
--   A_{\mathrm r}&=4S^2, & B_{\mathrm r}&=4V^2+2\eta^2(1+L_\alpha(M))^2.
--   \end{aligned}
--   $$
--   The first row concerns the flux and the second concerns the shifted reaction.
--
--   In each row, the first coefficient weights the squared raw perturbation quotient and the second weights the squared perturbation values in the corresponding source estimate.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityMatchedSourceDQ.lean, lines 86-284, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_93.hex_9e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedFluxDQ
import Definitions.hex_34.hex_62.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedReactionDQ
import Definitions.hex_c5.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNonlinearity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Coefficient of the perturbation raw-quotient energy in the matched flux
raw-source estimate. -/
def matchedFluxRawQSquareConstant
    (p : CMParams) (M eta : ℝ) : ℝ :=
  4 * matchedFluxQuotientQSquareConstant p M eta
/-- Coefficient of the perturbation value energy in the matched flux
raw-source estimate. -/
def matchedFluxRawWSquareConstant
    (p : CMParams) (M Brel DU eta h : ℝ) : ℝ :=
  4 * matchedFluxQuotientQSquareConstant p M eta * eta ^ 2 +
    2 * matchedFluxQuotientWSquareConstant p M Brel DU eta h +
    2 * eta ^ 2 * capWeightedFluxSquareConstant p M eta
/-- Coefficient of the perturbation raw-quotient energy in the matched
shifted-reaction raw-source estimate. -/
def matchedShiftedReactionRawQSquareConstant
    (p : CMParams) (M : ℝ) : ℝ :=
  4 * capShiftedReactionSpatialDQSelfConst p M ^ 2
/-- Coefficient of the perturbation value energy in the matched
shifted-reaction raw-source estimate. -/
def matchedShiftedReactionRawWSquareConstant
    (p : CMParams) (M eta DU : ℝ) : ℝ :=
  4 * capShiftedReactionSpatialDQValueConst p M eta DU ^ 2 +
    2 * eta ^ 2 * (1 + reactionLip p.α M) ^ 2
end Chemotaxis.Paper1
end
end


