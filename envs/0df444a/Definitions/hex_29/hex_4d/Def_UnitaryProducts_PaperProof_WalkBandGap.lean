-- Prove2me | Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
-- name    : UnitaryProducts_PaperProof_WalkBandGap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:28:03.985736+00:00
-- url     : https://prove2.me/theorems/294d009b-e159-5c33-b559-a40a1fffbbf3
-- title:
--   Walk Band Gap
-- statement:
--   Definitions and structural lemmas for Walk Band Gap, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


