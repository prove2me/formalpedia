-- Prove2me | Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
-- name    : UnitaryProducts_Prose_ExactCorrection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:07:57.141565+00:00
-- url     : https://prove2.me/theorems/1bba4a93-cce8-5b31-a526-6ad3c1bec98e
-- title:
--   Exact Correction
-- statement:
--   Definitions and structural lemmas for Exact Correction, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose


