-- Prove2me | Definitions.hex_90.hex_fe.Def_Common_MixedShimura_IsFrame
-- name    : Common_MixedShimura_IsFrame
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:06.662714+00:00
-- url     : https://prove2.me/theorems/90fedcc7-be7e-593a-ad10-8e3fc9cabd77
-- title:
--   Frame at a mixed point
-- statement:
--   A predicate saying a matrix is a frame at $\mu$: $\mu$ is in the domain, the transpose of the adjoint acts on it as $-1$, and it has full rank.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:204 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
import Definitions.hex_ee.hex_67.Def_Common_MixedShimura_hermitianDomain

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

def IsFrame (μ : Fin n → ℂ) (B : FrameMatrix D μ₀) : Prop :=
  μ ∈ hermitianDomain D μ₀ ∧ (adjointMatrix D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = complexDimension D μ₀


