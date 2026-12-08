-- Prove2me | Definitions.hex_09.hex_2d.Def_Common_PureShimura_FrameMatrix
-- name    : Common_PureShimura_FrameMatrix
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:28.475325+00:00
-- url     : https://prove2.me/theorems/092df67b-052c-5bae-bf2c-0e887064bb35
-- title:
--   Frame matrices
-- statement:
--   The type of complex matrices with $n$ rows and as many columns as the complex dimension.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:37 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_2d.hex_0e.Def_Common_PureShimura_complexDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)

abbrev FrameMatrix := Fin n → Fin (complexDimension L J₀) → ℂ


