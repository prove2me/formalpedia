-- Prove2me | Definitions.hex_6c.hex_a7.Def_ZilberPinkHeights_PureShimuraBounds_ackermannBound
-- name    : ZilberPinkHeights_PureShimuraBounds_ackermannBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:17.359927+00:00
-- url     : https://prove2.me/theorems/6ca7d9e8-9489-5983-a9b5-f1f2026418ff
-- title:
--   Ackermann bound for pure case
-- statement:
--   A numeric bound defined as the Ackermann function at level 20 applied to $s+9$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:250

import Mathlib
import Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
import Definitions.hex_09.hex_2d.Def_Common_PureShimura_FrameMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)


