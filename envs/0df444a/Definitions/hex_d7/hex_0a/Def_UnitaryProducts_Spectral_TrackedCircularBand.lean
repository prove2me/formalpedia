-- Prove2me | Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
-- name    : UnitaryProducts_Spectral_TrackedCircularBand
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:04:40.493949+00:00
-- url     : https://prove2.me/theorems/d70a41f1-fc99-53bc-8940-b6864d2b584b
-- title:
--   Tracked Circular Band
-- statement:
--   Definitions and structural lemmas for Tracked Circular Band, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
namespace UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def spectralBottom (A : 𝕄) : ℝ := ‖A‖-‖algebraMap ℝ 𝕄 ‖A‖-A‖
end UnitaryProducts


