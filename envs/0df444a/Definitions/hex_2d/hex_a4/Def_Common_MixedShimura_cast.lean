-- Prove2me | Definitions.hex_2d.hex_a4.Def_Common_MixedShimura_cast
-- name    : Common_MixedShimura_cast
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:11.056506+00:00
-- url     : https://prove2.me/theorems/2da47fae-903a-5930-b88a-0a83c524529a
-- title:
--   Cast rational vectors to a field
-- statement:
--   Casts a vector of rationals to a vector over a field.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:168 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex
variable {n : ℕ}

def cast (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)


