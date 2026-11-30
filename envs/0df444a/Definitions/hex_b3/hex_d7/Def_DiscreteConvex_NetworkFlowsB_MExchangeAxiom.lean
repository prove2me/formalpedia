-- Prove2me | Definitions.hex_b3.hex_d7.Def_DiscreteConvex_NetworkFlowsB_MExchangeAxiom
-- name    : DiscreteConvex_NetworkFlowsB_MExchangeAxiom
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-28T02:23:19.141773+00:00
-- url     : https://prove2.me/theorems/b3d7801a-41b7-40c7-af4d-33f65ca23dd1
-- title:
--   MExchangeAxiom
-- statement:
--   Axiom (M-EXC[Z]): $f$ is an integer-domain M-convex function.
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.133, Eq. (6.1), redeclared.)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.133, Eq. (6.1), redeclared

import Mathlib
import Definitions.hex_a6.hex_73.Def_DiscreteConvex_NetworkFlowsB_DomZ
import Definitions.hex_32.hex_d1.Def_DiscreteConvex_NetworkFlowsB_SuppPos
import Definitions.hex_5e.hex_96.Def_DiscreteConvex_NetworkFlowsB_SuppNeg

namespace DiscreteConvex.NetworkFlowsB

open Classical
open scoped Pointwise
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
/-- Axiom (M-EXC[Z]): `f` is an (integer-domain) M-convex function. -/
def MExchangeAxiom (f : (V → ℤ) → WithTop ℝ) : Prop :=
  ∀ x ∈ DomZ f, ∀ y ∈ DomZ f, ∀ u ∈ SuppPos x y, ∃ v ∈ SuppNeg x y,
    f x + f y ≥
      f (fun w => x w - (if w = u then (1:ℤ) else 0) + (if w = v then (1:ℤ) else 0)) +
      f (fun w => y w + (if w = u then (1:ℤ) else 0) - (if w = v then (1:ℤ) else 0))

end DiscreteConvex.NetworkFlowsB


