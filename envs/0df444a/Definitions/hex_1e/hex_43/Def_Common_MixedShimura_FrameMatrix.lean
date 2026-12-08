-- Prove2me | Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
-- name    : Common_MixedShimura_FrameMatrix
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:28.66558+00:00
-- url     : https://prove2.me/theorems/1e439054-9ebc-5c4a-96af-29e9797cdf7f
-- title:
--   Frame matrices for mixed data
-- statement:
--   The type of complex matrices with $n$ rows and as many columns as the complex dimension.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:202 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_0e.hex_13.Def_Common_MixedShimura_complexDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}
variable (D : Datum n)
variable (μ₀ : Fin n → ℂ)

abbrev FrameMatrix := Fin n → Fin (complexDimension D μ₀) → ℂ


