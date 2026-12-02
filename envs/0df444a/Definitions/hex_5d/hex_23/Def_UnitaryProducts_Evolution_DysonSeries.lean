-- Prove2me | Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
-- name    : UnitaryProducts_Evolution_DysonSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:03:30.614656+00:00
-- url     : https://prove2.me/theorems/5d23166f-fe4f-5f88-92ed-6195f44e0f87
-- title:
--   Dyson Series
-- statement:
--   Definitions and structural lemmas for Dyson Series, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DysonSeries.lean

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


