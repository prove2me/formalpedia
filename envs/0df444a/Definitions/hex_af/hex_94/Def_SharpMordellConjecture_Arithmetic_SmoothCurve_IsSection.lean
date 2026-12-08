-- Prove2me | Definitions.hex_af.hex_94.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsSection
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsSection
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:05.003488+00:00
-- url     : https://prove2.me/theorems/af94a341-bb2c-52d6-aee0-c3e62faca645
-- title:
--   Section with prescribed value
-- statement:
--   A predicate that $s$ times the $m$-th power of $dt$ is a pluriform on the curve, and that $s$ takes the nonzero value $a$ at the point.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:433

import Mathlib
import Definitions.hex_55.hex_3b.Def_Common_Arithmetic_SmoothCurve_power
import Definitions.hex_99.hex_77.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_VanishesAt
import Definitions.hex_be.hex_8f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_pluriforms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)
variable {C}

def IsSection (x : C.Point) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • Common.Arithmetic.SmoothCurve.power F m (D F _ t) ∈ C.pluriforms T m ∧ VanishesAt x.centre (s - algebraMap F _ a) ∧ a ≠ 0


