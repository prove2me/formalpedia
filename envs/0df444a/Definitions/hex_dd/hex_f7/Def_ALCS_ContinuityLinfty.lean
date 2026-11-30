-- Prove2me | Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
-- name    : ALCS_ContinuityLinfty
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:13:47.76558+00:00
-- url     : https://prove2.me/theorems/ddf762ee-3d01-5a40-b0c1-86f56ac96229
-- title:
--   Continuity Linfty
-- statement:
--   Definitions and structural lemmas for Continuity Linfty, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityLinfty.lean

module
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
namespace ALCS
end ALCS
end


