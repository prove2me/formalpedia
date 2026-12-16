-- Prove2me | Definitions.hex_8a.hex_ff.Def_Chemotaxis_Paper1_Theorem12EnergyConstruction
-- name    : Chemotaxis_Paper1_Theorem12EnergyConstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:42.440352+00:00
-- url     : https://prove2.me/theorems/8afffe82-78b3-5f09-b099-9f39d9f30b83
-- title:
--   Scalar normalization of the weighted perturbation energy
-- statement:
--   For weight exponent $\eta$, speed $c$, solution $u$, wave profile $U$ and time $t$, the scalar energy is defined from the corresponding half energy by
--   $$
--   E_{\eta,c}(u,U;t)=2\,E_{\eta,c}^{\mathrm{half}}(u,U;t).
--   $$
--   The half energy itself is not defined in this entry.
--
--   This definition fixes the normalization of the scalar energy used in the stability statement.
-- source:
--   Chemotaxis/Paper1/Theorem12EnergyConstruction.lean, lines 33-37, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Twice the natural half-energy is the scalar energy used by the theorem
statement. -/
def weightedEnergy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * weightedHalfEnergy η c u U t
end Chemotaxis.Paper1
end
end


