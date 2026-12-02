-- Prove2me | Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
-- name    : UnitaryProducts_PaperProof_ThmTransfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:17:27.315487+00:00
-- url     : https://prove2.me/theorems/1a064ec9-a5a6-572a-8113-7d75736decda
-- title:
--   Thm Transfer
-- statement:
--   Definitions and structural lemmas for Thm Transfer, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmTransfer.lean

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


