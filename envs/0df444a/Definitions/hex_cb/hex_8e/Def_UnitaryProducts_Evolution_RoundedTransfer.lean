-- Prove2me | Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
-- name    : UnitaryProducts_Evolution_RoundedTransfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:49.633496+00:00
-- url     : https://prove2.me/theorems/cb8e842a-cdd5-51ab-8952-45e840112fd1
-- title:
--   Rounded Transfer
-- statement:
--   Definitions and structural lemmas for Rounded Transfer, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
namespace UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace PaperProof
end PaperProof
end UnitaryProducts


