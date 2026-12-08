-- Prove2me | Definitions.hex_10.hex_76.Def_UniformBombieriLang_UniformPoints_PointBounds_Count_v2
-- name    : UniformBombieriLang_UniformPoints_PointBounds_Count_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:30.447879+00:00
-- url     : https://prove2.me/theorems/1076e0b6-fb84-5aaf-ab57-853680644011
-- title:
--   Uniform point count statement
-- statement:
--   A uniform property: if every function field of a component is of general type, then the number of $K$-points of $X$ is at most the bound.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:94

import Mathlib
import Definitions.hex_bd.hex_89.Def_UniformBombieriLang_UniformBounds_GeneralPosition_Dominates_v2
import Definitions.hex_78.hex_f5.Def_UniformBombieriLang_UniformBounds_GeneralPosition_points_v2
import Definitions.hex_30.hex_95.Def_UniformBombieriLang_UniformPoints_PointBounds_Uniformly_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
namespace UniformPoints.PointBounds
open MvPolynomial IntermediateField UniformBounds.GeneralPosition Set

def Count : Prop := Uniformly fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → Common.BirationalTypes.GeneralType k (adjoin k (range ξ))) → (points K X).encard ≤ B


