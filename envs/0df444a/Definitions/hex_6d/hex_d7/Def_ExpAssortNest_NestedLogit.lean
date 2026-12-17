-- Prove2me | Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
-- name    : ExpAssortNest_NestedLogit
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:11.256006+00:00
-- url     : https://prove2.me/theorems/6dd7a260-7032-59ae-83d7-5c0225ded9c1
-- title:
--   Section 4 — the two-level Nested Logit model with outside option (eqs. (1)–(3))
-- statement:
--   A partition $\mathcal N$ of $[n]$ into nests, item weights $v_i>0$, dissimilarity parameters $\lambda_N\in[0,1]$ and, for nests with $\lambda_N=0$, a nest weight $v_N>0$. For $S\subseteq[n]$,
--   $$v_N(S)=\Big(\sum_{i\in N\cap S}v_i\Big)^{\lambda_N}\ (\lambda_N\in(0,1]),\qquad v_N(S)=v_N\,\mathbf 1(N\cap S\neq\emptyset)\ (\lambda_N=0),$$
--   $$\phi(i,S)=\frac{v_{N(i)}(S)}{1+\sum_{N\in\mathcal N}v_N(S)}\cdot\frac{v_i}{\sum_{j\in N(i)\cap S}v_j}\ (i\in S),\qquad \phi(0,S)=\frac{1}{1+\sum_{N\in\mathcal N}v_N(S)}.$$
--
--   **Formalization Note** The outside option $0$ is `none : Option (Fin n)`, item $i$ is `some i`. The partition is a `Finpartition` of `Finset.univ` and `nest i` $=N(i)$. `lam` and `vNest` are functions on finite sets of items, constrained only on the nests. $\phi(i,S)=0$ for an item $i\notin S$. Positivity of $v_N$ is implicit in the paper.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Section 4, eqs. (1)–(3), p. 11

import Mathlib

namespace ExpAssortNest

/-!
# The two-level Nested Logit model with an outside option (Section 4, eqs. (1)–(3))

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Section 4, p. 11.

A partition `𝒩` of the items `[n]` into nests; each item has a preference weight `v_i > 0`;
each nest has a dissimilarity parameter `λ_N ∈ [0, 1]`, and a nest with `λ_N = 0` has a
nest-level preference weight `v_N`. For an assortment `S ⊆ [n]`
`v_N(S) = (∑_{i ∈ N ∩ S} v_i)^{λ_N}` if `λ_N ∈ (0, 1]` and `v_N(S) = v_N · 1(N ∩ S ≠ ∅)` if
`λ_N = 0`;
`φ(i, S) = v_{N(i)}(S) / (1 + ∑_{N ∈ 𝒩} v_N(S)) · v_i / ∑_{j ∈ N(i) ∩ S} v_j` for `i ∈ S`, and
`φ(0, S) = 1 / (1 + ∑_{N ∈ 𝒩} v_N(S))` for the outside option `0`.

**Formalization Note.**
* Items are `Fin n`; the outside option is `none : Option (Fin n)` and item `i` is `some i`.
* The partition is a `Finpartition` of `Finset.univ`; its parts are the nests (nonempty,
  pairwise disjoint, covering `[n]`), and `nest i = N(i)` is the part containing `i`.
* `lam` and `vNest` are functions on all finite sets of items; only their values on the
  nests are used, and the constraints `λ_N ∈ [0, 1]`, `v_N > 0` (when `λ_N = 0`) are imposed on
  the nests only. Positivity of `v_N` is implicit in the paper (it is a preference weight).
* `phi x S` is `φ(x, S)`; it is `0` for an item `i ∉ S` (the paper defines `φ(i, S)` only
  for `i ∈ S ∪ {0}`; an item that is not offered is never chosen).
-/

/-- A two-level Nested Logit model on items `Fin n` (Section 4, p. 11). -/
structure NestedLogit (n : ℕ) where
  /-- The nest partition `𝒩`. -/
  P : Finpartition (Finset.univ : Finset (Fin n))
  /-- Item preference weights `v_i`. -/
  v : Fin n → ℝ
  /-- Dissimilarity parameters `λ_N` (only the values on nests matter). -/
  lam : Finset (Fin n) → ℝ
  /-- Nest-level weights `v_N`, used for nests with `λ_N = 0`. -/
  vNest : Finset (Fin n) → ℝ
  v_pos : ∀ i, 0 < v i
  lam_nonneg : ∀ N ∈ P.parts, 0 ≤ lam N
  lam_le_one : ∀ N ∈ P.parts, lam N ≤ 1
  vNest_pos : ∀ N ∈ P.parts, lam N = 0 → 0 < vNest N

namespace NestedLogit

variable {n : ℕ} (M : NestedLogit n)

/-- `N(i)`, the nest containing item `i`. -/
def nest (i : Fin n) : Finset (Fin n) := M.P.part i

/-- The nest weight `v_N(S)` within an assortment `S` (p. 11). -/
noncomputable def nestWeight (N S : Finset (Fin n)) : ℝ :=
  if M.lam N = 0 then (if (N ∩ S).Nonempty then M.vNest N else 0)
  else (∑ i ∈ N ∩ S, M.v i) ^ M.lam N

/-- The choice probability `φ(x, S)` with outside option `0 = none`, eqs. (1)–(3), p. 11. -/
noncomputable def phi (x : Option (Fin n)) (S : Finset (Fin n)) : ℝ :=
  match x with
  | none => 1 / (1 + ∑ N ∈ M.P.parts, M.nestWeight N S)
  | some i =>
      if i ∈ S then
        M.nestWeight (M.nest i) S / (1 + ∑ N ∈ M.P.parts, M.nestWeight N S) *
          (M.v i / ∑ j ∈ M.nest i ∩ S, M.v j)
      else 0

end NestedLogit

end ExpAssortNest


