-- Prove2me | Definitions.hex_0e.hex_13.Def_Common_MixedShimura_complexDimension
-- name    : Common_MixedShimura_complexDimension
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:16.760788+00:00
-- url     : https://prove2.me/theorems/0e13aa8c-e43e-5e92-8a9b-e52e6bf32bc6
-- title:
--   Complex dimension of a mixed domain
-- statement:
--   The number $n$ minus the rank of the adjoint plus identity at the base point.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:200 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum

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

def complexDimension : ℕ := n - (adjointMatrix D.L ℂ μ₀ + 1).rank


