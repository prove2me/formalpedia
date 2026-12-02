-- Prove2me | Definitions.hex_9b.hex_c5.Def_UnitaryProducts_Walks_TrackedBandMultiplicity
-- name    : UnitaryProducts_Walks_TrackedBandMultiplicity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:27:30.342162+00:00
-- url     : https://prove2.me/theorems/9bc5b32e-3e56-5368-a1ed-635d62e07cfb
-- title:
--   Tracked Band Multiplicity
-- statement:
--   Definitions and structural lemmas for Tracked Band Multiplicity, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBandMultiplicity.lean

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Paper


