-- Prove2me | Definitions.hex_e3.hex_b2.Def_SzpiroConjectureSharp_Corollaries_faltingsHeightInt
-- name    : SzpiroConjectureSharp_Corollaries_faltingsHeightInt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:13.340556+00:00
-- url     : https://prove2.me/theorems/e3b218e0-dcd6-5268-b57b-03a2e13d5b30
-- title:
--   Faltings height of an integral curve
-- statement:
--   Defined as $-\tfrac12\log$ of the curve area of the complex base change of an integral Weierstrass curve.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:94

import Mathlib
import Definitions.hex_22.hex_b8.Def_SzpiroConjectureSharp_Corollaries_curveArea

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open IsDedekindDomain NumberField Real Module MeasureTheory

noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea (W.map (Int.castRingHom ℂ)))


