-- Prove2me | Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
-- name    : UnitaryProducts_Paper_EvolutionAndFineSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:26:24.743185+00:00
-- url     : https://prove2.me/theorems/aa249657-014a-563b-ad0b-182751682c80
-- title:
--   Evolution And Fine Steps
-- statement:
--   Definitions and structural lemmas for Evolution And Fine Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/EvolutionAndFineSteps.lean

module
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator ENNReal
open Complex Set MeasureTheory
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Paper


