-- Prove2me | Definitions.hex_de.hex_50.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPsiHeight
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsPsiHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:35.473988+00:00
-- url     : https://prove2.me/theorems/de50f1be-1a6e-5c10-88f1-8b1f71ccf014
-- title:
--   Height of the form $\psi$
-- statement:
--   A predicate that a function $h$ on pairs is, up to a bounded error, given by heights coming from some pointed family with ample logarithm and finite moduli.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:611

import Mathlib
import Definitions.hex_fe.hex_ba.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsAmple
import Definitions.hex_cc.hex_de.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPresentation
import Definitions.hex_0d.hex_72.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PairFunction
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
import Definitions.hex_04.hex_96.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_FiniteModuli
import Definitions.hex_18.hex_ac.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HasHeight
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def IsPsiHeight (γ n : ℕ) (h : PairFunction) : Prop := ∃ (Φ : PointedFamily) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), IsAmple Φ.π Φ.log ∧
    Φ.FiniteModuli (n - 1) ∧ 0 < k ∧ IsPresentation Φ.log s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = γ → P.degree = n - 1 → ∃ w, Φ.HasHeight s r k (n - 1) P w ∧ |h F P - w| ≤ c


