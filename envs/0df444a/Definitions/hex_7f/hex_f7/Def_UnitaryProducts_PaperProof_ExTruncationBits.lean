-- Prove2me | Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
-- name    : UnitaryProducts_PaperProof_ExTruncationBits
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:17:54.573033+00:00
-- url     : https://prove2.me/theorems/7ff7b287-97e8-5268-a32a-e941b117469d
-- title:
--   Ex Truncation Bits
-- statement:
--   Definitions and structural lemmas for Ex Truncation Bits, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


