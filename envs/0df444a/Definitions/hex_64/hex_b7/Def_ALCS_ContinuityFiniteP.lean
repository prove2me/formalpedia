-- Prove2me | Definitions.hex_64.hex_b7.Def_ALCS_ContinuityFiniteP
-- name    : ALCS_ContinuityFiniteP
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:00:55.862606+00:00
-- url     : https://prove2.me/theorems/64b79f36-722a-5d18-b554-ec15d0b7789d
-- title:
--   Continuity Finite P
-- statement:
--   Definitions and structural lemmas for Continuity Finite P, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityFiniteP.lean

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
namespace ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)
end ALCS


