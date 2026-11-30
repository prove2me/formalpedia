-- Prove2me | Definitions.hex_62.hex_7d.Def_DiscreteConvex_ConjugacyDualityB_FromEReal
-- name    : DiscreteConvex_ConjugacyDualityB_FromEReal
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-28T01:27:53.096192+00:00
-- url     : https://prove2.me/theorems/627de4c3-f2dd-4be6-96fe-cff80ca89c19
-- title:
--   FromEReal
-- statement:
--   The projection $\mathbb R\cup\{\pm\infty\}\to\mathbb R\cup\{+\infty\}$ sending $-\infty$ to the junk value $+\infty$.
--
--   (Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.212, Eq. (8.11), redeclared.)
-- source:
--   Murota, Discrete Convex Analysis, SIAM 2003, DOI 10.1137/1.9780898718508, p.212, Eq. (8.11), redeclared

import Mathlib

namespace DiscreteConvex.ConjugacyDualityB

open Classical
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The projection `R∪{±∞} → R∪{+∞}` sending `-∞` to the junk value `+∞`. -/
def FromEReal (v : EReal) : WithTop ℝ := WithBot.unbotD ⊤ v

end DiscreteConvex.ConjugacyDualityB


