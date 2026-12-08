-- Prove2me | Definitions.hex_4c.hex_2e.Def_Common_MixedShimuraBounds_HeightAtMost
-- name    : Common_MixedShimuraBounds_HeightAtMost
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:15.833311+00:00
-- url     : https://prove2.me/theorems/4c2ec28c-9b37-5ad7-8f9a-243ed84aed43
-- title:
--   Height bound at most $s$
-- statement:
--   A predicate saying all numerators and denominators of the entries of a rational vector are at most $s$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:279 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimuraBounds
open Matrix
variable {n : ℕ}

def HeightAtMost (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s


