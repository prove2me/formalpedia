-- Prove2me | Definitions.hex_5f.hex_09.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedHeight
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PointedHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:11.783351+00:00
-- url     : https://prove2.me/theorems/5f09f296-02b8-5434-80ad-03f7d49bcda4
-- title:
--   Pointed height statement
-- statement:
--   A statement that for each pointed family with ample logarithm and finite moduli, the height bound holds for every $\epsilon > 0$ with some constant $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:574

import Mathlib
import Definitions.hex_fe.hex_ba.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsAmple
import Definitions.hex_cc.hex_de.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPresentation
import Definitions.hex_04.hex_96.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_FiniteModuli
import Definitions.hex_04.hex_de.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HeightAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def PointedHeight (g n : ℕ) : Prop := ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), IsAmple Φ.π Φ.log → Φ.FiniteModuli n → 0 < k →
    IsPresentation Φ.log s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.HeightAt s r k g n d ε B


