-- Prove2me | Definitions.hex_d5.hex_9a.Def_UniformBombieriLang_UniformPoints_PointBounds_Lang_v2
-- name    : UniformBombieriLang_UniformPoints_PointBounds_Lang_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:26.146979+00:00
-- url     : https://prove2.me/theorems/d59a9582-4009-5680-a720-bd5764414363
-- title:
--   Uniform Lang statement
-- statement:
--   A uniform property: the $K$-points of $X$ lie in a bounded number of irreducible closed pieces, each cut out in bounded degree and not dominating a general-type variety.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:92

import Mathlib
import Definitions.hex_8b.hex_4e.Def_UniformBombieriLang_DynamicalSetting_Irred_v2
import Definitions.hex_bd.hex_89.Def_UniformBombieriLang_UniformBounds_GeneralPosition_Dominates_v2
import Definitions.hex_78.hex_f5.Def_UniformBombieriLang_UniformBounds_GeneralPosition_points_v2
import Definitions.hex_30.hex_95.Def_UniformBombieriLang_UniformPoints_PointBounds_Uniformly_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
namespace UniformPoints.PointBounds
open MvPolynomial IntermediateField DynamicalSetting UniformBounds.GeneralPosition Set

def Lang : Prop := Uniformly fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z


