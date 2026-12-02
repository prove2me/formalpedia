-- Prove2me | Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale
-- name    : UnitaryProducts_Evolution_EnergyRescale
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:07:51.419166+00:00
-- url     : https://prove2.me/theorems/c3499640-f22d-50ea-b4f1-73166d195772
-- title:
--   Energy Rescale
-- statement:
--   Definitions and structural lemmas for Energy Rescale, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/EnergyRescale.lean

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


