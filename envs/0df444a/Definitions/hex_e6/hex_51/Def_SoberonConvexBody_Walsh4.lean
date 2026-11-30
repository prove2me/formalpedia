-- Prove2me | Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
-- name    : SoberonConvexBody_Walsh4
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:53:48.455795+00:00
-- url     : https://prove2.me/theorems/e651fd0c-937d-4fbb-bfba-e3e612147120
-- title:
--   Walsh4
-- statement:
--   Definitions and structural lemmas for Walsh4, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean

import Mathlib
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
namespace Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
abbrev Pattern := Fin 4 → Bool
abbrev Index := Finset (Fin 4)
def charZ (I : Index) (s : Pattern) : ℤ :=
  ∏ i ∈ I, if s i then 1 else -1
def char (I : Index) (s : Pattern) : ℝ := (charZ I s : ℝ)
def transform (m : Pattern → ℝ) (I : Index) : ℝ :=
  ∑ s : Pattern, char I s * m s
end Walsh4
end SoberonConvexBody


