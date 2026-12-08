-- Prove2me | Definitions.hex_48.hex_e5.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_HasValue
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_HasValue
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:46.596248+00:00
-- url     : https://prove2.me/theorems/48e5c55e-f138-5948-a0cb-f466b7a2f156
-- title:
--   Function takes a value at a complex point
-- statement:
--   A predicate saying a function-field element $f$ is defined at a complex point $p$ of an integral scheme and takes the value $z$ there.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:75

import Mathlib
import Definitions.hex_bc.hex_8d.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

def HasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z


