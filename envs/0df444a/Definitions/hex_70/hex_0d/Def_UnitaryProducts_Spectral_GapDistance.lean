-- Prove2me | Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
-- name    : UnitaryProducts_Spectral_GapDistance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:16:44.568361+00:00
-- url     : https://prove2.me/theorems/700d66c5-ca5b-50e0-9c65-e3df2ae669e2
-- title:
--   Gap Distance
-- statement:
--   Definitions and structural lemmas for Gap Distance, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/GapDistance.lean

module
public import Definitions.hex_e0.hex_75.Def_UnitaryProducts_Approximation_TruncationLevels
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Set Real
noncomputable section
namespace UnitaryProducts.Corrector
end UnitaryProducts.Corrector
namespace UnitaryProducts.Separation
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Separation


