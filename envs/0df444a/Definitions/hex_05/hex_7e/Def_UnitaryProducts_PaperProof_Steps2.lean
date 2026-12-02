-- Prove2me | Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
-- name    : UnitaryProducts_PaperProof_Steps2
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:18:31.542088+00:00
-- url     : https://prove2.me/theorems/057e0e5c-3cf3-52d5-b3e4-b3b94dda76d0
-- title:
--   Steps2
-- statement:
--   Definitions and structural lemmas for Steps2, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Steps2.lean

module
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


