-- Prove2me | Definitions.hex_41.hex_9e.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_instIsIntegralX
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_instIsIntegralX
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:46.26385+00:00
-- url     : https://prove2.me/theorems/419e55f4-02da-5058-9584-e97679e8ab23
-- title:
--   Smooth curve is an integral scheme
-- statement:
--   Instance showing the underlying scheme of a smooth curve is integral, deduced from geometric integrality.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:38

import Mathlib
import Definitions.hex_bc.hex_8d.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom


