-- Prove2me | Definitions.hex_13.hex_80.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_UniformModel
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_UniformModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:41.470833+00:00
-- url     : https://prove2.me/theorems/1380afd1-e0b0-5858-b6ac-452d52abc930
-- title:
--   Uniform model for curves
-- statement:
--   A predicate on a bound function $G$: smooth curves of genus at least 2 with many points have a polynomial model of degree at most $G(g)$ and height bounded in terms of $G$ and the discriminant.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:101

import Mathlib
import Definitions.hex_8c.hex_78.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_Point
import Definitions.hex_dc.hex_49.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_genus
import Definitions.hex_9b.hex_a1.Def_UniformMordellCountSharp_Corollaries_Curves_DegreeLe
import Definitions.hex_56.hex_6c.Def_UniformMordellCountSharp_Corollaries_Curves_IsModel
import Definitions.hex_bf.hex_fd.Def_UniformMordellCountSharp_Corollaries_Curves_height

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
namespace Arithmetic.SmoothCurve
open Corollaries.Curves Module NumberField Polynomial

def UniformModel (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  G C.genus < ENat.card C.Point → ∃ (P : F[X][X]) (t y : C.field), IsModel P t y ∧ Corollaries.Curves.DegreeLe P (G C.genus) ∧
    height P ≤ G (C.genus + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


