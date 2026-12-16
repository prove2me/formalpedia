-- Prove2me | Definitions.hex_14.hex_a0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:08.153412+00:00
-- url     : https://prove2.me/theorems/14a00a41-8a87-5f40-8dac-af810222f634
-- title:
--   Amplitude-scaled lower-barrier constants
-- statement:
--   For tail amplitude $Q$, decay rates $\kappa,\widetilde\kappa$, and speed $c$, let $K_1(\kappa,\widetilde\kappa;m,\gamma)$ denote the unit-amplitude constant for the adverse term and let $\Delta(c,\widetilde\kappa)$ denote the speed denominator. Define
--   $$
--   K_Q=Q^\gamma K_1(\kappa,\widetilde\kappa;m,\gamma),\qquad D_{\min}=\frac{1+|\chi|K_Q}{\Delta(c,\widetilde\kappa)}.
--   $$
--
--   The first constant records the amplitude dependence of the adverse term, and the second gives the corresponding threshold for the lower-barrier coefficient.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityScaledPlateauOperatorNatural.lean, lines 21-30, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The Lemma-4.2 bad-term constant for a tail trap of amplitude `Q`. -/
def paperScaledSubsolutionK
    (p : CMParams) (Q kappa kappaTilde : ℝ) : ℝ :=
  Q ^ p.γ * paperSubsolutionK 1 kappa kappaTilde p.m p.γ
/-- The corresponding lower-barrier `D` threshold. -/
def paperScaledDMin
    (p : CMParams) (Q kappa kappaTilde c : ℝ) : ℝ :=
  (1 + |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde) /
    paperSpeedDenominator c kappaTilde
end Chemotaxis.Paper1
end
end


