-- Prove2me | Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
-- name    : UnitaryProducts_PaperProof_UnifiedProducts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:36:04.063889+00:00
-- url     : https://prove2.me/theorems/5dce2d84-e492-546f-9601-4c1ac73619e6
-- title:
--   Unified Products
-- statement:
--   Definitions and structural lemmas for Unified Products, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedProducts.lean

module
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
end UnitaryProducts.PaperProof


