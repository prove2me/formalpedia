-- Prove2me | Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
-- name    : UnitaryProducts_Approximation_MidpointError
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:20:23.736527+00:00
-- url     : https://prove2.me/theorems/bce4805f-4517-58fe-aa07-e57b59a7883a
-- title:
--   Midpoint Error
-- statement:
--   Definitions and structural lemmas for Midpoint Error, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MidpointError.lean

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
namespace UnitaryProducts.Prose
open UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Prose
namespace UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Paper


