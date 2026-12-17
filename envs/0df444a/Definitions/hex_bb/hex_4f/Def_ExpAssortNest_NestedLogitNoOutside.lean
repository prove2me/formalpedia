-- Prove2me | Definitions.hex_bb.hex_4f.Def_ExpAssortNest_NestedLogitNoOutside
-- name    : ExpAssortNest_NestedLogitNoOutside
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:04:15.39047+00:00
-- url     : https://prove2.me/theorems/bb4fdb76-bc2b-5bf0-b718-c6fb6e702267
-- title:
--   Section 4.4 — the Nested Logit model without outside option (eq. (6))
-- statement:
--   For the same parameters, without outside option,
--   $$\phi(i,S)=\frac{v_{N(i)}(S)}{\sum_{N\in\mathcal N}v_N(S)}\cdot\frac{v_i}{\sum_{j\in N(i)\cap S}v_j},\qquad i\in S,$$
--   and $\phi(i,S)=0$ for $i\notin S$ (`phiNo i S`).
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Section 4.4, eq. (6), p. 17

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit

namespace ExpAssortNest

/-!
# The Nested Logit model without outside option (Section 4.4, eq. (6))

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Section 4.4, eq. (6), p. 17.

Same parameters as with an outside option, but no item `0`:
`φ(i, S) = v_{N(i)}(S) / ∑_{N ∈ 𝒩} v_N(S) · v_i / ∑_{j ∈ N(i) ∩ S} v_j` for `i ∈ S`.

**Formalization Note.** `phiNo i S` is `φ(i, S)` of eq. (6), and `0` for `i ∉ S`.
-/

namespace NestedLogit

variable {n : ℕ} (M : NestedLogit n)

/-- The choice probability `φ(i, S)` without outside option, eq. (6), p. 17. -/
noncomputable def phiNo (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  if i ∈ S then
    M.nestWeight (M.nest i) S / (∑ N ∈ M.P.parts, M.nestWeight N S) *
      (M.v i / ∑ j ∈ M.nest i ∩ S, M.v j)
  else 0

end NestedLogit

end ExpAssortNest


