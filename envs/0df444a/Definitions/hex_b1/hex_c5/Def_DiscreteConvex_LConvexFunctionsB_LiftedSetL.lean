-- Prove2me | Definitions.hex_b1.hex_c5.Def_DiscreteConvex_LConvexFunctionsB_LiftedSetL
-- name    : DiscreteConvex_LConvexFunctionsB_LiftedSetL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-28T00:20:59.713163+00:00
-- url     : https://prove2.me/theorems/b1c56707-e307-405a-9a6f-ce797b93595f
-- title:
--   LiftedSetL
-- statement:
--   The lift of a set $D\subseteq\mathbb Z^V$ to $\mathbb Z^{\tilde V}$ (as `Option V`), mirroring `LiftedFunctionL`.
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.178, Eq. (7.2)-analogue for sets.)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.178, Eq. (7.2)-analogue for sets

import Mathlib

namespace DiscreteConvex.LConvexFunctionsB

open Classical
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The lift of a set `D ⊆ Zⱽ` to `Z^Ṽ` (as `Option V`), mirroring `LiftedFunctionL`. -/
def LiftedSetL (D : Set (V → ℤ)) : Set (Option V → ℤ) :=
  {p : Option V → ℤ | (fun v => p (some v) - p none) ∈ D}

end DiscreteConvex.LConvexFunctionsB


