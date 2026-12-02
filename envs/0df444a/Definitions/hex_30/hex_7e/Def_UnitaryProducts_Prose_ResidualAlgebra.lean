-- Prove2me | Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
-- name    : UnitaryProducts_Prose_ResidualAlgebra
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:02:27.170587+00:00
-- url     : https://prove2.me/theorems/307efcbf-f2bb-535b-a3f9-d520e1c8a579
-- title:
--   Residual Algebra
-- statement:
--   Definitions and structural lemmas for Residual Algebra, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex
namespace UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose


