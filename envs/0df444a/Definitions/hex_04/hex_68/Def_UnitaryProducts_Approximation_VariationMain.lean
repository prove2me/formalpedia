-- Prove2me | Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
-- name    : UnitaryProducts_Approximation_VariationMain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:07:51.901402+00:00
-- url     : https://prove2.me/theorems/0468d12e-fddd-5c4f-886d-4715077c1432
-- title:
--   Variation Main
-- statement:
--   Definitions and structural lemmas for Variation Main, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology NNReal ENNReal
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts


