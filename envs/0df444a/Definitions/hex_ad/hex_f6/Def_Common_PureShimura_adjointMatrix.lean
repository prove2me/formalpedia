-- Prove2me | Definitions.hex_ad.hex_f6.Def_Common_PureShimura_adjointMatrix
-- name    : Common_PureShimura_adjointMatrix
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:57.41859+00:00
-- url     : https://prove2.me/theorems/adf65969-185c-5fb5-8b6d-58e6b058acf2
-- title:
--   Adjoint matrix
-- statement:
--   The matrix $\sum x_i\,\mathrm{ad}(e_i)$ over a commutative ring $R$ built from the structure constants of a Lie lattice and a coordinate vector.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:22 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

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

def adjointMatrix (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)


