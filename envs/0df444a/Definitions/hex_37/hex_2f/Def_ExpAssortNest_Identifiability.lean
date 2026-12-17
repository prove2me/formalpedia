-- Prove2me | Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability
-- name    : ExpAssortNest_Identifiability
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:41.016362+00:00
-- url     : https://prove2.me/theorems/372f677c-cc41-5385-99cf-e20580390c5a
-- title:
--   Assumption 1 — identifiability: $\lambda_N=1$ iff $|N|=1$
-- statement:
--   Assumption 1 (Identifiability): for every nest $N\in\mathcal N$, $\lambda_N=1$ if and only if $|N|=1$.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Assumption 1, p. 11

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit

namespace ExpAssortNest

/-!
# Assumption 1 (Identifiability)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Assumption 1, p. 11: `λ_N = 1` if and only if `|N| = 1`.

**Formalization Note.** The condition is imposed on every nest `N ∈ 𝒩` (the parts of the
partition). The paper's cross-references print it as "Theorem 1".
-/

namespace NestedLogit

variable {n : ℕ}

/-- Assumption 1: for every nest `N`, `λ_N = 1 ↔ |N| = 1`. -/
def Identifiable (M : NestedLogit n) : Prop :=
  ∀ N ∈ M.P.parts, M.lam N = 1 ↔ N.card = 1

end NestedLogit

end ExpAssortNest


