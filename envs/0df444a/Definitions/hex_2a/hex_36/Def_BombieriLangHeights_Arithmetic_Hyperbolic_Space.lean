-- Prove2me | Definitions.hex_2a.hex_36.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Space
-- name    : BombieriLangHeights_Arithmetic_Hyperbolic_Space
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:47.780883+00:00
-- url     : https://prove2.me/theorems/2a36d337-342d-54d2-8b4b-32d7e6cdff5f
-- title:
--   Complex coordinate space
-- statement:
--   The space of $n$-tuples of complex numbers.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:217

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace Arithmetic.Hyperbolic

abbrev Space (n : ℕ) : Type := Fin n → ℂ


