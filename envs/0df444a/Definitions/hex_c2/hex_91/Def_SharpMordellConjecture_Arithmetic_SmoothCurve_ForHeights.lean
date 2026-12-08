-- Prove2me | Definitions.hex_c2.hex_91.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_ForHeights
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_ForHeights
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:42.837479+00:00
-- url     : https://prove2.me/theorems/c291ef69-dedc-51cc-8d4e-3d6ab9c9a98d
-- title:
--   Property over all pointed families
-- statement:
--   A predicate that a property of pairs, heights, and constants holds for all pointed families with ample logarithm and presentations, for a given genus and degree.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:644

import Mathlib
import Definitions.hex_fe.hex_ba.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsAmple
import Definitions.hex_cc.hex_de.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPresentation
import Definitions.hex_18.hex_ac.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HasHeight
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField Polynomial

def ForHeights (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    IsAmple Φ.π Φ.log → 0 < k → IsPresentation Φ.log s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.genus = g → Φ.HasHeight s r k n P w → Q P w c


