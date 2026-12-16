-- Prove2me | Definitions.hex_fc.hex_d6.Def_Chemotaxis_Paper3_MinimalSteadyWAClassicalProfiles
-- name    : Chemotaxis_Paper3_MinimalSteadyWAClassicalProfiles
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:10:35.008749+00:00
-- url     : https://prove2.me/theorems/fcd655c5-f1de-5690-a070-9c16c7e26804
-- title:
--   Fourier reconstruction of the population and signal profiles
-- statement:
--   For each real amplitude $a$, the definitions take the population coefficients from the parameterized branch and obtain the signal coefficients by subtracting the constant unit from the denominator coefficients. Both sequences belong to the real even subspace of the order two weighted Wiener algebra. Evaluating their Fourier series gives the spatial profiles
--   $$
--   u_a(x)=1+a h_a(x),\qquad v_a(x)=1+a(Rh_a)(x),
--   $$
--   where $h_a$ is the normalized branch profile and $R$ is the signal resolvent.
--
--   These definitions pass from the coefficient representation of the branch to the physical population and signal on the unit interval, with the signal distinguished from the denominator $1+v_a$.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWAClassicalProfiles.lean, lines 29-80, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_64.hex_50.Def_Chemotaxis_Paper3_MinimalSteadyWADirection
import Definitions.hex_35.hex_18.Def_Chemotaxis_Paper3_StaticWAEvalTransfer
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Filter Set Topology
open Chemotaxis.Wiener
def minimalSteadyPopulationCoeff (a : ℝ) : WA 2 :=
  blownPopulation (minimalSteadyBranchPoint a)
/-- Since `blownDenominator = 1 + v`, subtracting the algebra unit gives the
physical signal `v = 1 + a R h`. -/
def minimalSteadySignalCoeff (a : ℝ) : WA 2 :=
  blownDenominator (minimalSteadyBranchPoint a) - 1
def minimalSteadyPopulationEvenReal (a : ℝ) : EvenRealWA 2 :=
  blownPopulationEvenReal (minimalSteadyBranchPoint a)
def minimalSteadySignalEvenReal (a : ℝ) : EvenRealWA 2 :=
  ⟨minimalSteadySignalCoeff a,
    (evenRealSubmodule 2).sub_mem
      (blownDenominatorEvenReal (minimalSteadyBranchPoint a)).2
      (one_mem_evenReal 2)⟩
@[simp]
theorem minimalSteadyPopulationCoeff_zero :
    minimalSteadyPopulationCoeff 0 = 1 := by
  rw [minimalSteadyPopulationCoeff,
    minimalSteadyBranchPoint_zero, blownPopulation_base]
@[simp]
theorem minimalSteadySignalCoeff_zero :
    minimalSteadySignalCoeff 0 = 1 := by
  rw [minimalSteadySignalCoeff,
    minimalSteadyBranchPoint_zero, blownDenominator_base, two_smul]
  abel
def minimalSteadyPopulation (a : ℝ) : ℝ → ℝ :=
  staticEval (minimalSteadyPopulationCoeff a)
def minimalSteadySignal (a : ℝ) : ℝ → ℝ :=
  staticEval (minimalSteadySignalCoeff a)
end Chemotaxis.M3Counterexample
end
end


