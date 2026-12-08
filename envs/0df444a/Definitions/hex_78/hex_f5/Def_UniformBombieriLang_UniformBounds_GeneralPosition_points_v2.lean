-- Prove2me | Definitions.hex_78.hex_f5.Def_UniformBombieriLang_UniformBounds_GeneralPosition_points_v2
-- name    : UniformBombieriLang_UniformBounds_GeneralPosition_points_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:48.383836+00:00
-- url     : https://prove2.me/theorems/78f52d87-e830-5dd0-98d5-e0afb8a36159
-- title:
--   Points with coordinates in a subset
-- statement:
--   The points of $X$ whose coordinates all lie in the set $K$.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:74

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
noncomputable section
namespace UniformBounds.GeneralPosition
open MvPolynomial IntermediateField
section
variable {k : Type} [Field k] {N : ℕ}

def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}


