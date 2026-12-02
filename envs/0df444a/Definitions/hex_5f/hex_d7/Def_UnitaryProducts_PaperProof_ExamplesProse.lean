-- Prove2me | Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
-- name    : UnitaryProducts_PaperProof_ExamplesProse
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:35:28.84796+00:00
-- url     : https://prove2.me/theorems/5fd7e7e8-b706-5d87-bcd2-f1e6ca3f289c
-- title:
--   Examples Prose
-- statement:
--   Definitions and structural lemmas for Examples Prose, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


