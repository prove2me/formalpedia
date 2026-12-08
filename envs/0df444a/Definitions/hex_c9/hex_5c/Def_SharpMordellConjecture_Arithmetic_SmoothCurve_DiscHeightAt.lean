-- Prove2me | Definitions.hex_c9.hex_5c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscHeightAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_DiscHeightAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:50.445348+00:00
-- url     : https://prove2.me/theorems/c95c734a-3250-55b5-80ee-c7b9f479b114
-- title:
--   Discriminant height bound
-- statement:
--   A statement that for curves of genus $g$ over fields of degree at most $r$ with good reduction outside $S$, a height bound holds with constants $1+\epsilon$ and $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:377

import Mathlib
import Definitions.hex_c2.hex_f0.Def_SharpMordellConjecture_Arithmetic_MilnorWood_HeightLe
import Definitions.hex_52.hex_db.Def_SharpMordellConjecture_Arithmetic_MilnorWood_regularOff
import Definitions.hex_e4.hex_1e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsExpansion
import Definitions.hex_6d.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsGoodOutside
import Definitions.hex_3d.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_bound
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

def DiscHeightAt (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.Point)
  j S, finrank ℚ F ≤ r → C.genus = g → IsExpansion x j → C.IsGoodOutside S →
    HeightLe g (regularOff j) (bound S (1 + ε) (1 + ε) B)


