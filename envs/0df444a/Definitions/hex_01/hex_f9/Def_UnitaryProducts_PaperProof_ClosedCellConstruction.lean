-- Prove2me | Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
-- name    : UnitaryProducts_PaperProof_ClosedCellConstruction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:20:20.47528+00:00
-- url     : https://prove2.me/theorems/01f983f6-c78a-59ce-9c84-0c8cde84b9a0
-- title:
--   Closed Cell Construction
-- statement:
--   Definitions and structural lemmas for Closed Cell Construction, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def closedCell (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄) (τ : ℝ) : 𝕄 :=
  complexSpectralMultiplier Ω hΩ (closedCellMultiplier τ) D
end UnitaryProducts.PaperProof


