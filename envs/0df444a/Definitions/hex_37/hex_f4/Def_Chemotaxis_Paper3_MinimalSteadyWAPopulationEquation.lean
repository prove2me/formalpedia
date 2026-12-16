-- Prove2me | Definitions.hex_37.hex_f4.Def_Chemotaxis_Paper3_MinimalSteadyWAPopulationEquation
-- name    : Chemotaxis_Paper3_MinimalSteadyWAPopulationEquation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:39.039327+00:00
-- url     : https://prove2.me/theorems/37f4a3cc-c94d-59ea-a5ba-0fd2a3245b69
-- title:
--   Physical population flux residual along the minimal steady branch
-- statement:
--   For every real branch parameter $a$, let $U_a$ and $V_a$ denote the population and signal Fourier coefficients, let $D_a$ denote the denominator factor at the corresponding branch point, and let $\chi_a$ denote the sensitivity. The physical flux residual is the order-one weighted Wiener element
--
--   $$
--   J_a=D_a\,\partial_x U_a-\chi_a U_a^3\,\partial_x V_a,
--   $$
--
--   where differentiation and multiplication are taken in the Fourier representation.
--
--   The residual records the difference between the denominator-weighted population gradient and the cubic chemotactic contribution in the steady population flux. Its definition does not assert that the difference vanishes.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWAPopulationEquation.lean, lines 74-79, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fc.hex_d6.Def_Chemotaxis_Paper3_MinimalSteadyWAClassicalProfiles
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Filter Topology
open Chemotaxis.Wiener
def minimalSteadyPhysicalFluxResidual (a : ℝ) : WA 1 :=
  incl21 (blownDenominator (minimalSteadyBranchPoint a)) *
      derivative21CLM (minimalSteadyPopulationCoeff a) -
    minimalSteadySensitivity a •
      (incl21 (minimalSteadyPopulationCoeff a ^ 3) *
        derivative21CLM (minimalSteadySignalCoeff a))
end Chemotaxis.M3Counterexample
end
end


