-- Prove2me | Definitions.hex_7c.hex_17.Def_MultiunitProphetEVT_CompComplexity
-- name    : MultiunitProphetEVT_CompComplexity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:10.893657+00:00
-- url     : https://prove2.me/theorems/7c176103-1875-558d-975d-e8619432965d
-- title:
--   Competition complexity $\mathcal C^\pi_k(F)$ (eq. (22))
-- statement:
--   For a ratio $A$ (the asymptotic competitive ratio $ACR^\pi_k(F)$ of a policy),
--   $$\mathcal C(A)=\liminf_{n\to\infty}\ \inf_{m\ge n}\Big\{\frac mn:\ A\,U(m)\ge U(n)\Big\}$$
--   (eq. (22), p. 16), with $U(n)=F^{\leftarrow}(1-1/n)$.
--
--   **Formalization Note** The infimum is a real `sInf` and the $\liminf$ is `Filter.liminf` on $\mathbb R$; for $A\in(0,1]$ and $U(m)\to\infty$ the set is nonempty and bounded below by $1$. This is eq. (22), the quantity Proposition 7.2 computes; Definition 7.1's version with $V^\pi(m,k)\ge\mu_{n,k}$ is not used.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Section 7.1, eq. (22), p. 16

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

/-!
# Competition complexity, eq. (22)

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Section 7.1, eq. (22), p. 16 (PDF 16):
`𝒞^π_k(F) := liminf_{n→∞} inf_{m ≥ n} {m/n : ACR^π_k(F) U(m) ≥ U(n)}`.

**Formalization Note.**
* `compCplx μ A` is eq. (22) with the ratio `ACR^π_k(F)` passed as the number `A`
  (`A = ACR_k(F)` for π = DP, `A = apx_k(F)` for π = CE). Proposition 7.2 is about this
  quantity (eq. (22)), not about Definition 7.1's `V^π(m, k) ≥ µ_{n,k}` version, whose
  equivalence with (22) the paper asserts without proof.
* The inner infimum is a real `sInf` of the set `{m/n : m ≥ n, A·U(m) ≥ U(n)}`; `liminf` is
  Mathlib's `Filter.liminf` on `ℝ`. For `A ∈ (0, 1]` and `U(m) → ∞` (the case `γ ∈ (0, 1)` of
  Proposition 7.2) the set is nonempty and bounded below by `1`, so the `sInf` is the paper's
  infimum; the `n = 0` term (`m/0 = 0` in Lean) does not affect the `liminf`.
-/

open Filter

/-- Eq. (22): `liminf_n inf_{m ≥ n} {m/n : A·U(m) ≥ U(n)}` with `U(n) = F←(1 − 1/n)`. -/
noncomputable def compCplx (μ : MeasureTheory.Measure ℝ) (A : ℝ) : ℝ :=
  liminf (fun n : ℕ => sInf {r : ℝ | ∃ m : ℕ, n ≤ m ∧ r = (m : ℝ) / n ∧ U μ n ≤ A * U μ m}) atTop

end MultiunitProphetEVT


