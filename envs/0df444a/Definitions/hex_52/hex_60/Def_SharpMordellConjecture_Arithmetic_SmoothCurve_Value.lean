-- Prove2me | Definitions.hex_52.hex_60.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Value
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Value
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:46.100587+00:00
-- url     : https://prove2.me/theorems/52609045-898a-5ed3-a6e0-efa8fbf16c8f
-- title:
--   Value of a function at a point
-- statement:
--   A predicate that a function has value $z$ at a point of a scheme, given by evaluating a local representative.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:477

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

def Value {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z


