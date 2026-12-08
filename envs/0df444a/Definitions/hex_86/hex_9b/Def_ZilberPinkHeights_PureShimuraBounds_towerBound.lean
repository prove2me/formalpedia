-- Prove2me | Definitions.hex_86.hex_9b.Def_ZilberPinkHeights_PureShimuraBounds_towerBound
-- name    : ZilberPinkHeights_PureShimuraBounds_towerBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:14.010078+00:00
-- url     : https://prove2.me/theorems/869b5466-5116-505a-a347-1c900cd7ef8d
-- title:
--   Tower bound
-- statement:
--   A numeric bound given by an iterated tower of twos of height $n^2+99$ applied to $\delta+e+\kappa$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:252

import Mathlib
import Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
import Definitions.hex_09.hex_2d.Def_Common_PureShimura_FrameMatrix
import Definitions.hex_27.hex_b7.Def_ZilberPinkHeights_PureShimuraBounds_iteratedTower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def towerBound (n κ δ e : ℕ) : ℕ := iteratedTower (n ^ 2 + 99) (δ + e + κ)


