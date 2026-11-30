-- Prove2me | Definitions.hex_24.hex_ee.Def_ALCS_Solution
-- name    : ALCS_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:14:10.131256+00:00
-- url     : https://prove2.me/theorems/24ee43ab-f2ed-5fc5-b9bd-2c0365fb3b4c
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/Solution.lean

module
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace PalomarALCS
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
local notation "L∞(ℝ₊; " U ")" => Lp U ∞ (volume.restrict (Set.Ici (0 : ℝ)))
end PalomarALCS


