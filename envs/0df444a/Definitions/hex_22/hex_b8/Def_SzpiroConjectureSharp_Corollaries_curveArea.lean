-- Prove2me | Definitions.hex_22.hex_b8.Def_SzpiroConjectureSharp_Corollaries_curveArea
-- name    : SzpiroConjectureSharp_Corollaries_curveArea
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:01.144483+00:00
-- url     : https://prove2.me/theorems/22b838d7-daeb-5263-9db9-8936132de473
-- title:
--   Area of a complex curve
-- statement:
--   Twice the integral over $\mathbb{C}$ of the reciprocal norm of the cubic polynomial of a complex Weierstrass curve.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:92

import Mathlib
import Definitions.hex_ff.hex_9c.Def_SzpiroConjectureSharp_Corollaries_twoCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open IsDedekindDomain NumberField Real Module MeasureTheory

noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹


