-- Prove2me | Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
-- name    : UnitaryProducts_Spectral_EndpointTransfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:19:28.61035+00:00
-- url     : https://prove2.me/theorems/bcd7f531-3510-5e9c-8ba4-ce6d5a0cc1db
-- title:
--   Endpoint Transfer
-- statement:
--   Definitions and structural lemmas for Endpoint Transfer, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/EndpointTransfer.lean

module
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
namespace UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.Paper


