-- Prove2me | Definitions.hex_be.hex_8f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_pluriforms
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_pluriforms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:16.08453+00:00
-- url     : https://prove2.me/theorems/be8f0d0e-0cb4-59d7-9688-30e06ece238c
-- title:
--   Pluricanonical forms regular away from a set
-- statement:
--   The submodule of $m$-fold tensor powers of differentials that are regular at every point outside a given set $T$ of points.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:423

import Mathlib
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_b3.hex_dd.Def_Common_Arithmetic_SmoothCurve_pluriformsOn
import Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair
import Definitions.hex_ea.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)

def pluriforms (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, Common.Arithmetic.SmoothCurve.pluriformsOn F m (Common.Arithmetic.SmoothCurve.localRing y)


