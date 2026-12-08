-- Prove2me | Definitions.hex_9a.hex_4f.Def_Common_PureShimura_IsFrame
-- name    : Common_PureShimura_IsFrame
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:26.440238+00:00
-- url     : https://prove2.me/theorems/9a4f8937-6483-597b-a730-82ed9eb7b090
-- title:
--   Frame at a point
-- statement:
--   A predicate saying a matrix is a frame at $J$: $J$ is in the domain, the adjoint acts on it as multiplication by $i$, and it has full rank.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:39 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_09.hex_2d.Def_Common_PureShimura_FrameMatrix
import Definitions.hex_1a.hex_34.Def_Common_PureShimura_hermitianDomain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)

def IsFrame (J : Fin n → ℝ) (B : FrameMatrix L J₀) : Prop :=
  J ∈ hermitianDomain L J₀ ∧ (adjointMatrix L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = complexDimension L J₀


