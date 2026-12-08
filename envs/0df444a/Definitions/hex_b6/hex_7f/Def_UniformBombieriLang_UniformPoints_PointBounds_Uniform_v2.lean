-- Prove2me | Definitions.hex_b6.hex_7f.Def_UniformBombieriLang_UniformPoints_PointBounds_Uniform_v2
-- name    : UniformBombieriLang_UniformPoints_PointBounds_Uniform_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:26.307486+00:00
-- url     : https://prove2.me/theorems/b67fcaf7-055d-5a61-ab8b-c263ca914e52
-- title:
--   Uniform Bombieri-Lang vanishing statement
-- statement:
--   A uniform property: if $X$ dominates a general-type variety then some polynomial of bounded degree vanishes on the $K$-points of $X$ but not on all of $X$.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:90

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

def Uniform : Prop := Uniformly fun B K X => (∃ e, Dominates e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0


