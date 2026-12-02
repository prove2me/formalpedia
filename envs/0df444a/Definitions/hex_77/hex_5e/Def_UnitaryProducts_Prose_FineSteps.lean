-- Prove2me | Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
-- name    : UnitaryProducts_Prose_FineSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:23.250182+00:00
-- url     : https://prove2.me/theorems/775e4f66-f667-5e23-9dee-e065b6f01367
-- title:
--   Fine Steps
-- statement:
--   Definitions and structural lemmas for Fine Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
namespace UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose


