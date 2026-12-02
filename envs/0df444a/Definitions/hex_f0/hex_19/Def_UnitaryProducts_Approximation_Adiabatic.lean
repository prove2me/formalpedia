-- Prove2me | Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
-- name    : UnitaryProducts_Approximation_Adiabatic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:02:51.981136+00:00
-- url     : https://prove2.me/theorems/f019544e-52db-545c-9cbe-111d7242d053
-- title:
--   Adiabatic
-- statement:
--   Definitions and structural lemmas for Adiabatic, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Adiabatic.lean

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


