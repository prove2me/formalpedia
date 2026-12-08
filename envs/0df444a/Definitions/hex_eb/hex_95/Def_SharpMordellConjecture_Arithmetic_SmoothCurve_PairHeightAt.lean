-- Prove2me | Definitions.hex_eb.hex_95.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PairHeightAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PairHeightAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:22.411172+00:00
-- url     : https://prove2.me/theorems/eb959bdd-8f76-5614-ba0d-10c32a32a2cf
-- title:
--   Pair height bound
-- statement:
--   A statement bounding the divisor height of ideals attached to pointed pairs of genus $g$ and degree $n$, with constants depending on $\epsilon$ and $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:381

import Mathlib
import Definitions.hex_43.hex_40.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightLe
import Definitions.hex_e4.hex_1e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsExpansion
import Definitions.hex_83.hex_b2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodOutside
import Definitions.hex_40.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsIdeal
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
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

def PairHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.genus = g → P.degree = n → IsExpansion P.x j → P.IsIdeal j I → P.IsGoodOutside S →
    DivisorHeightLe g I (bound S (1 + ε) (1 + ε) B)


