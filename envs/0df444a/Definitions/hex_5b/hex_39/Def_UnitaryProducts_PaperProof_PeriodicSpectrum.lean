-- Prove2me | Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
-- name    : UnitaryProducts_PaperProof_PeriodicSpectrum
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:22:24.620733+00:00
-- url     : https://prove2.me/theorems/5b39d1b4-6679-5a2e-ba70-fcb8cc572a31
-- title:
--   Periodic Spectrum
-- statement:
--   Definitions and structural lemmas for Periodic Spectrum, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


