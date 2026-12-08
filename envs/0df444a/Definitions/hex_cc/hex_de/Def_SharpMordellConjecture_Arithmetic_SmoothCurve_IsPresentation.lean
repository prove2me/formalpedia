-- Prove2me | Definitions.hex_cc.hex_de.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPresentation
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsPresentation
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:43.655146+00:00
-- url     : https://prove2.me/theorems/ccdeeecd-771b-5b32-99b0-2b7d59d9d633
-- title:
--   Presentation of two tuples of functions
-- statement:
--   A predicate that at every point, the two tuples of functions have frames related by scaling with a $k$-th power of a given function.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:486

import Mathlib
import Definitions.hex_b9.hex_92.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsPresentation {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, IsFrame y s u ∧ IsFrame y r (u * c y ^ k)


