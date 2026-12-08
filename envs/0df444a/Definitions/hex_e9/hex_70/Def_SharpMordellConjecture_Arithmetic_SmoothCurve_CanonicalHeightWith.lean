-- Prove2me | Definitions.hex_e9.hex_70.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalHeightWith
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalHeightWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:45.920816+00:00
-- url     : https://prove2.me/theorems/e970761a-e9f2-5577-a5dc-ada7fd078f60
-- title:
--   Canonical height bound for curves
-- statement:
--   A statement that canonical-form height bounds hold for pointed curves after base change, with an explicit bound in $a$, $b$, $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:446

import Mathlib
import Definitions.hex_0d.hex_da.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalLe
import Definitions.hex_91.hex_56.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsBaseChange
import Definitions.hex_83.hex_b2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodOutside
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
import Definitions.hex_3d.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_bound
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)
variable {C}

def CanonicalHeightWith (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x' : C'.Point) S,
  finrank ℚ F ≤ r → P.C.genus = g → P.Δ.card = n → P.degree = n → IsBaseChange p → p x'.centre = P.x.centre →
  P.IsGoodOutside S → ∀ m : ℕ, 0 < m → CanonicalLe x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)


