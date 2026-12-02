-- Prove2me | Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
-- name    : UnitaryProducts_Prose_UnifiedQuadrature
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:18:35.303397+00:00
-- url     : https://prove2.me/theorems/52c14160-c27d-5584-beac-439851d6666a
-- title:
--   Unified Quadrature
-- statement:
--   Definitions and structural lemmas for Unified Quadrature, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose


