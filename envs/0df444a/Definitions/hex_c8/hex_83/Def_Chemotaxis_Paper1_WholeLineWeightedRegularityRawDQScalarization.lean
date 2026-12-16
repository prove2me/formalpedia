-- Prove2me | Definitions.hex_c8.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQScalarization
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQScalarization
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:01.834662+00:00
-- url     : https://prove2.me/theorems/c8837ac8-cf81-5a31-8a42-7156360af054
-- title:
--   Scalar coefficients for the weakly singular estimate
-- statement:
--   Write $G$ for the cap growth bound at $(\eta,c,T)$ and set $a=2G\eta$ and $b=2G\,2/\sqrt{4\pi}$. Let $K_{F,Q},K_{R,Q}$ be the matched squared flux and shifted reaction constants for the quotient term, and let $K_{F,W}^{(1)},K_{R,W}$ be the corresponding reference constants, with the flux reference constant evaluated at increment one. The six coefficients are
--   $$
--   \begin{aligned}
--   A_0&=e^\eta bF,& A_1&=(1+e^\eta)aF,\\
--   C_0&=|\chi|a\sqrt{K_{F,Q}}+2G\sqrt{K_{R,Q}},& C_1&=|\chi|b\sqrt{K_{F,Q}},\\
--   D_0&=|\chi|a\sqrt{K_{F,W}^{(1)}}+2G\sqrt{K_{R,W}},& D_1&=|\chi|b\sqrt{K_{F,W}^{(1)}}.
--   \end{aligned}
--   $$
--
--   These definitions isolate the regular and inverse-square-root time factors in the homogeneous, quotient-dependent, and reference contributions to the scalar estimate.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQScalarization.lean, lines 23-58, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b8.hex_1b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedSourceDQ
import Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
def rawDQHenryA0 (eta c T F : ℝ) : ℝ :=
  Real.exp eta *
    (2 * capMildGrowthBound eta c T *
      (2 / Real.sqrt (4 * Real.pi))) * F
def rawDQHenryA1 (eta c T F : ℝ) : ℝ :=
  (2 * capMildGrowthBound eta c T * eta +
    Real.exp eta * (2 * capMildGrowthBound eta c T * eta)) * F
def rawDQHenryC0
    (p : CMParams) (M eta c T : ℝ) : ℝ :=
  |p.χ| * (2 * capMildGrowthBound eta c T * eta) *
      Real.sqrt (matchedFluxRawQSquareConstant p M eta) +
    2 * capMildGrowthBound eta c T *
      Real.sqrt (matchedShiftedReactionRawQSquareConstant p M)
def rawDQHenryC1
    (p : CMParams) (M eta c T : ℝ) : ℝ :=
  |p.χ| *
    (2 * capMildGrowthBound eta c T *
      (2 / Real.sqrt (4 * Real.pi))) *
    Real.sqrt (matchedFluxRawQSquareConstant p M eta)
def rawDQHenryD0
    (p : CMParams) (M Brel DU eta c T : ℝ) : ℝ :=
  |p.χ| * (2 * capMildGrowthBound eta c T * eta) *
      Real.sqrt (matchedFluxRawWSquareConstant p M Brel DU eta 1) +
    2 * capMildGrowthBound eta c T *
      Real.sqrt (matchedShiftedReactionRawWSquareConstant p M eta DU)
def rawDQHenryD1
    (p : CMParams) (M Brel DU eta c T : ℝ) : ℝ :=
  |p.χ| *
    (2 * capMildGrowthBound eta c T *
      (2 / Real.sqrt (4 * Real.pi))) *
    Real.sqrt (matchedFluxRawWSquareConstant p M Brel DU eta 1)
end Chemotaxis.Paper1
end
end


