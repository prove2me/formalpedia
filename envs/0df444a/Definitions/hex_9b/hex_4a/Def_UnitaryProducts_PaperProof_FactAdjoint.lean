-- Prove2me | Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
-- name    : UnitaryProducts_PaperProof_FactAdjoint
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:27.524019+00:00
-- url     : https://prove2.me/theorems/9b4a05fa-917e-59b1-b2fc-116654a68a2b
-- title:
--   Fact Adjoint
-- statement:
--   Definitions and structural lemmas for Fact Adjoint, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FactAdjoint.lean

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Real Complex Set UnitaryProducts.Corrector
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse UnitaryProducts.Prose
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


