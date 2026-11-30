-- Prove2me | Definitions.hex_b8.hex_ed.Def_DiscreteConvex_ConjugacyDualityC_MNat2Convex
-- name    : DiscreteConvex_ConjugacyDualityC_MNat2Convex
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-28T01:45:12.804958+00:00
-- url     : https://prove2.me/theorems/b8ed969b-02ad-47ad-9540-e317a23d78b4
-- title:
--   MNat2Convex
-- statement:
--   $f$ is M$^\natural_2$-convex: the sum of two M$^\natural$-convex functions.
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.226.)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.226

import Mathlib
import Definitions.hex_a1.hex_2d.Def_DiscreteConvex_ConjugacyDualityC_MNaturalConvex

namespace DiscreteConvex.ConjugacyDualityC

open Classical
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- `f` is M♮₂-convex: the sum of two M♮-convex functions. -/
def MNat2Convex (f : (V → ℤ) → WithTop ℝ) : Prop :=
  ∃ f1 f2 : (V → ℤ) → WithTop ℝ, MNaturalConvex f1 ∧ MNaturalConvex f2 ∧
    f = fun x => f1 x + f2 x

end DiscreteConvex.ConjugacyDualityC


