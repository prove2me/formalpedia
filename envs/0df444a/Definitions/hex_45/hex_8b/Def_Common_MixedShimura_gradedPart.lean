-- Prove2me | Definitions.hex_45.hex_8b.Def_Common_MixedShimura_gradedPart
-- name    : Common_MixedShimura_gradedPart
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:47.347702+00:00
-- url     : https://prove2.me/theorems/458bb552-20c2-599b-bbe8-3d1cea2cbb2b
-- title:
--   Graded part of a Lie lattice
-- statement:
--   The set of vectors on which the adjoint of a weight vector acts as multiplication by $k$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:170 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_2d.hex_a4.Def_Common_MixedShimura_cast
import Definitions.hex_ad.hex_f6.Def_Common_PureShimura_adjointMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}

def gradedPart (L : LieLattice n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | adjointMatrix L R (cast R w) *ᵥ x = (k : R) • x}


