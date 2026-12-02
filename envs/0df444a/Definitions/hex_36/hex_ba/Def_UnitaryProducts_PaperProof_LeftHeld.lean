-- Prove2me | Definitions.hex_36.hex_ba.Def_UnitaryProducts_PaperProof_LeftHeld
-- name    : UnitaryProducts_PaperProof_LeftHeld
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:20:20.243054+00:00
-- url     : https://prove2.me/theorems/36ba5853-f9db-5b0e-84cf-8b88d8627c89
-- title:
--   Left Held
-- statement:
--   Definitions and structural lemmas for Left Held, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LeftHeld.lean

module
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


