-- Prove2me | Definitions.hex_04.hex_96.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_FiniteModuli
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_FiniteModuli
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:52.606206+00:00
-- url     : https://prove2.me/theorems/0496f42a-f1a7-587d-a918-465ae28d0ba6
-- title:
--   Finite moduli condition
-- statement:
--   A predicate that, for pointed curves with $n$ distinct extra points over a field, only finitely many points of the family realize them.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:563

import Mathlib
import Definitions.hex_dd.hex_c6.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Point_centre
import Definitions.hex_d4.hex_33.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height
namespace PointedFamily
variable (Φ : PointedFamily)

def FiniteModuli (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve K) (x : C.Point) (y : Fin n → C.Point),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).centre ∈ Set.range Φ.z}.Finite


