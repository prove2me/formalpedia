-- Prove2me | Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
-- name    : UnitaryProducts_Evolution_Pieces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:11:56.39704+00:00
-- url     : https://prove2.me/theorems/18671285-d691-5301-93a8-4a717a5ef89a
-- title:
--   Pieces
-- statement:
--   Definitions and structural lemmas for Pieces, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Pieces.lean

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open Set Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
end UnitaryProducts


