-- Prove2me | Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
-- name    : UnitaryProducts_Comparison_EndpointFrame
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:17:34.591787+00:00
-- url     : https://prove2.me/theorems/104f3f88-282b-5f55-931d-ebaeb490d62a
-- title:
--   Endpoint Frame
-- statement:
--   Definitions and structural lemmas for Endpoint Frame, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointFrame.lean

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real Complex Set MeasureTheory
noncomputable section
namespace UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
end UnitaryProducts.Corrector
namespace UnitaryProducts
open UnitaryProducts.Corrector Matrix
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts
namespace UnitaryProducts.Dressed
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Dressed


