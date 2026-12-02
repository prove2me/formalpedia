-- Prove2me | Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
-- name    : UnitaryProducts_PaperProof_MatrixSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:18:15.22084+00:00
-- url     : https://prove2.me/theorems/b7df23ee-aa6f-55ae-a3d1-e80a3975c8e2
-- title:
--   Matrix Series
-- statement:
--   Definitions and structural lemmas for Matrix Series, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/MatrixSeries.lean

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


