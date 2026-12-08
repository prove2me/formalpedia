-- Prove2me | Definitions.hex_d1.hex_77.Def_Common_PureShimura_arithmeticAction
-- name    : Common_PureShimura_arithmeticAction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:46.16411+00:00
-- url     : https://prove2.me/theorems/d1774cdc-97c2-5411-8618-aa0e21afc858
-- title:
--   Arithmetic action on points
-- statement:
--   The action of an integer invertible matrix on real coordinate vectors by matrix-vector multiplication.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:42 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_ec.hex_51.Def_Common_PureShimura_LieLattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)

def arithmeticAction (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J


