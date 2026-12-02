-- Prove2me | Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
-- name    : UnitaryProducts_Corrector_SeparatedFrameBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:07:32.304463+00:00
-- url     : https://prove2.me/theorems/010424aa-a6bf-5f6e-a64b-60b86da4b5c6
-- title:
--   Separated Frame Bounds
-- statement:
--   Definitions and structural lemmas for Separated Frame Bounds, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameBounds.lean

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator FourierTransform
open Complex MeasureTheory Set
noncomputable section
namespace UnitaryProducts.Separation
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Separation


