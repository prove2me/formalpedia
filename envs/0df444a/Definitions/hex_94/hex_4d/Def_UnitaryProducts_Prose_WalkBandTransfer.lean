-- Prove2me | Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
-- name    : UnitaryProducts_Prose_WalkBandTransfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:28:14.724785+00:00
-- url     : https://prove2.me/theorems/944dc989-97f2-5664-91f3-0fa2211a203e
-- title:
--   Walk Band Transfer
-- statement:
--   Definitions and structural lemmas for Walk Band Transfer, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkBandTransfer.lean

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose


