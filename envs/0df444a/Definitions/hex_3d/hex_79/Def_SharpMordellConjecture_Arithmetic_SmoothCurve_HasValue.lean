-- Prove2me | Definitions.hex_3d.hex_79.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HasValue
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_HasValue
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:45.929017+00:00
-- url     : https://prove2.me/theorems/3d79c7af-859e-5d45-91ae-5e789fa74791
-- title:
--   Function takes a value at a complex point
-- statement:
--   A predicate saying a function-field element $f$ is defined at a complex point $p$ of an integral scheme and takes the value $z$ there.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:418

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

def HasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z


