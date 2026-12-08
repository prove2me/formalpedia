-- Prove2me | Definitions.hex_c4.hex_09.Def_BombieriLangHeights_Arithmetic_Hyperbolic_NoEntireCurve
-- name    : BombieriLangHeights_Arithmetic_Hyperbolic_NoEntireCurve
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:40.99421+00:00
-- url     : https://prove2.me/theorems/c409b8d2-2478-53f1-a62a-4645417803f5
-- title:
--   No entire curve
-- statement:
--   Holds when every entire holomorphic map into a set $S$ in complex space is constant on projective classes, i.e. all values are proportional.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:223

import Mathlib
import Definitions.hex_2a.hex_36.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Space

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace Arithmetic.Hyperbolic

def NoEntireCurve {N : ℕ} (S : Set (Space N)) : Prop := ∀ f : ℂ → Space N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i


