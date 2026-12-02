-- Prove2me | Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
-- name    : UnitaryProducts_Prose_SyncSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:17:27.162186+00:00
-- url     : https://prove2.me/theorems/b27708cb-d6d8-517a-b4fe-a281d7322925
-- title:
--   Sync Steps
-- statement:
--   Definitions and structural lemmas for Sync Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean

module
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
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


