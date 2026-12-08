-- Prove2me | Definitions.hex_fd.hex_b3.Def_Common_PureShimura_krullDimension
-- name    : Common_PureShimura_krullDimension
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:54.190652+00:00
-- url     : https://prove2.me/theorems/fdb31986-1e0e-5fa4-bb74-e08f2ef1baec
-- title:
--   Krull dimension of a set
-- statement:
--   The supremum of chain lengths of subvarieties contained in a set.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:73 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_bc.hex_96.Def_Common_PureShimura_chains

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def krullDimension (W : Set (Fin n → ℝ)) : ℕ := sSup (chains L J₀ Γ W)


