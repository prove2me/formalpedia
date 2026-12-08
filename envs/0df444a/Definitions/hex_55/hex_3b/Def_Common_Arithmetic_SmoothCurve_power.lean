-- Prove2me | Definitions.hex_55.hex_3b.Def_Common_Arithmetic_SmoothCurve_power
-- name    : Common_Arithmetic_SmoothCurve_power
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:36.29356+00:00
-- url     : https://prove2.me/theorems/553be5d4-3c46-54f2-94e4-5c79a43e8aa3
-- title:
--   Power of a differential form
-- statement:
--   The $m$-fold tensor power of a Kahler differential, as an element of the $m$-th tensor power over $K$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:68 (identical copy shared by BogomolovMiyaokaYau.lean, SharpMordellConjecture.lean)

import Mathlib
import Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def power (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω


