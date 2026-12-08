-- Prove2me | Definitions.hex_27.hex_b7.Def_ZilberPinkHeights_PureShimuraBounds_iteratedTower
-- name    : ZilberPinkHeights_PureShimuraBounds_iteratedTower
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:24.438617+00:00
-- url     : https://prove2.me/theorems/27b7524e-e410-50d2-b0fa-15bd445c741f
-- title:
--   Iterated tower of twos
-- statement:
--   The function that applies $x\mapsto 2^x$ repeatedly, $k$ times, starting from $x$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:208

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x


