-- Prove2me | Definitions.hex_f1.hex_93.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_pluriforms
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_pluriforms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:49.132487+00:00
-- url     : https://prove2.me/theorems/f1936613-83ef-5dbd-ba33-eb9fd80cb5cb
-- title:
--   Pluricanonical forms regular away from a set
-- statement:
--   The submodule of $m$-fold tensor powers of differentials that are regular at every point outside a given set $T$ of points.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:80

import Mathlib
import Definitions.hex_e8.hex_92.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_instAlgebraField
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_b3.hex_dd.Def_Common_Arithmetic_SmoothCurve_pluriformsOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)

def pluriforms (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, Common.Arithmetic.SmoothCurve.pluriformsOn F m (Common.Arithmetic.SmoothCurve.localRing y)


