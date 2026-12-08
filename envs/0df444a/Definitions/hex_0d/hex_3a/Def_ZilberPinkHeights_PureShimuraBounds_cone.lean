-- Prove2me | Definitions.hex_0d.hex_3a.Def_ZilberPinkHeights_PureShimuraBounds_cone
-- name    : ZilberPinkHeights_PureShimuraBounds_cone
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:22.099502+00:00
-- url     : https://prove2.me/theorems/0d3a1cb7-fe5d-55bb-85d4-bc17a4647b7d
-- title:
--   Affine cone over a subset
-- statement:
--   The set of nonzero scalar multiples of the coordinate vectors given by frame values of a family of functions, over points of the subset.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:228

import Mathlib
import Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
import Definitions.hex_9a.hex_4f.Def_Common_PureShimura_IsFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, Common.PureShimura.IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}


