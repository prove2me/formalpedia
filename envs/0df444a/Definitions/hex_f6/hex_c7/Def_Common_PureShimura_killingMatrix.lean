-- Prove2me | Definitions.hex_f6.hex_c7.Def_Common_PureShimura_killingMatrix
-- name    : Common_PureShimura_killingMatrix
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:53.568743+00:00
-- url     : https://prove2.me/theorems/f6c70fb2-c18f-56af-952e-e08a962f203d
-- title:
--   Killing form matrix
-- statement:
--   The matrix of the Killing form of a Lie lattice, with entries the traces of products of structure matrices.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:25 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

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

def killingMatrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)


