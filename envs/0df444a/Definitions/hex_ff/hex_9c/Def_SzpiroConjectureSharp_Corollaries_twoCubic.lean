-- Prove2me | Definitions.hex_ff.hex_9c.Def_SzpiroConjectureSharp_Corollaries_twoCubic
-- name    : SzpiroConjectureSharp_Corollaries_twoCubic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:24.286953+00:00
-- url     : https://prove2.me/theorems/ff9cb9cb-9b06-5299-9504-56ea33db0a4a
-- title:
--   Two-cubic polynomial
-- statement:
--   The polynomial $4x^3+b_2x^2+2b_4x+b_6$ attached to a Weierstrass curve.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:89

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open IsDedekindDomain NumberField Real Module MeasureTheory

def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆


