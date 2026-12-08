-- Prove2me | Definitions.hex_1a.hex_34.Def_Common_PureShimura_hermitianDomain
-- name    : Common_PureShimura_hermitianDomain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:51.682295+00:00
-- url     : https://prove2.me/theorems/1a34c833-a01c-5a07-8a18-abae324fdcb5
-- title:
--   Hermitian domain
-- statement:
--   The connected component of the period points containing a base point $J_0$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:33 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_b9.hex_fc.Def_Common_PureShimura_periodPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)

def hermitianDomain : Set (Fin n → ℝ) := connectedComponentIn (periodPoints L) J₀


