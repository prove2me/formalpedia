-- Prove2me | Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
-- name    : UnitaryProducts_PaperProof_WalkBandProjector
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:28:09.882036+00:00
-- url     : https://prove2.me/theorems/9eabfc13-f32e-53bd-ba24-8af37c9ae003
-- title:
--   Walk Band Projector
-- statement:
--   Definitions and structural lemmas for Walk Band Projector, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandProjector.lean

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Real Set Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
end UnitaryProducts.PaperProof


