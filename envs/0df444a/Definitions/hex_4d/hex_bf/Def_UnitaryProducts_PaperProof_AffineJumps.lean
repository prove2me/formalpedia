-- Prove2me | Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
-- name    : UnitaryProducts_PaperProof_AffineJumps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:33:11.321007+00:00
-- url     : https://prove2.me/theorems/4dbf628a-5869-50d8-aeba-20499ac7265c
-- title:
--   Affine Jumps
-- statement:
--   Definitions and structural lemmas for Affine Jumps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof
section MeanDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
end MeanDerivative
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
end UnitaryProducts.PaperProof


