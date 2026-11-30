-- Prove2me | Definitions.hex_a7.hex_3d.Def_DiscreteConvex_MConvexSets_ExchangeAxiomBMinus
-- name    : DiscreteConvex_MConvexSets_ExchangeAxiomBMinus
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-27T22:18:40.71383+00:00
-- url     : https://prove2.me/theorems/a73d6ce5-06d4-4b1d-ac91-1892680d315b
-- title:
--   One-sided minus exchange axiom (B-EXC-[Z])
-- statement:
--   Axiom **(B-EXC-[Z])**: for $x,y \in B$ and $u \in \operatorname{supp}^+(x-y)$, there is $v \in \operatorname{supp}^-(x-y)$ with $x-\chi_u+\chi_v \in B$.
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.103, axiom (B-EXC-[Z]).)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.103, axiom (B-EXC-[Z])

import Mathlib
import Definitions.hex_b5.hex_84.Def_DiscreteConvex_MConvexSets_CharVec
import Definitions.hex_09.hex_80.Def_DiscreteConvex_MConvexSets_SuppPos
import Definitions.hex_d6.hex_05.Def_DiscreteConvex_MConvexSets_SuppNeg

/-!
Murota, *Discrete Convex Analysis*, SIAM 2003, p.103, axiom (B-EXC-[Z]): the "one-sided minus"
variant of the M-convex set exchange axiom, in `DiscreteConvex.MConvexSets`.
-/

namespace DiscreteConvex.MConvexSets

/-- Axiom **(B-EXC-[Z])**: for `x, y ∈ B` and `u ∈ supp⁺(x-y)`, there is `v ∈ supp⁻(x-y)` such
that `x - χ_u + χ_v ∈ B` (only the `x`-side of (B-EXC[Z]) is required). -/
def ExchangeAxiomBMinus {V : Type*} [DecidableEq V] (B : Set (V → ℤ)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ u ∈ SuppPos x y, ∃ v ∈ SuppNeg x y,
    (fun w => x w - CharVec u w + CharVec v w) ∈ B

end DiscreteConvex.MConvexSets


