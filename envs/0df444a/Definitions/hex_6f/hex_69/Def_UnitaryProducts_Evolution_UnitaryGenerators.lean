-- Prove2me | Definitions.hex_6f.hex_69.Def_UnitaryProducts_Evolution_UnitaryGenerators
-- name    : UnitaryProducts_Evolution_UnitaryGenerators
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:08:48.556093+00:00
-- url     : https://prove2.me/theorems/6f69ac89-5edd-5e6f-9996-b09a1798ca88
-- title:
--   Unitary Generators
-- statement:
--   Definitions and structural lemmas for Unitary Generators, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/UnitaryGenerators.lean

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex
namespace UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


