-- Prove2me | Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
-- name    : UnitaryProducts_Approximation_SimulationError
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:56.746701+00:00
-- url     : https://prove2.me/theorems/ea6b2f1d-9379-5e2f-b3b0-72110c9eecdf
-- title:
--   Simulation Error
-- statement:
--   Definitions and structural lemmas for Simulation Error, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/SimulationError.lean

module
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace Prose
end Prose
end UnitaryProducts


