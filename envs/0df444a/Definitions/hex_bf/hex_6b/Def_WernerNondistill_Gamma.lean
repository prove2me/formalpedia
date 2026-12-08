-- Prove2me | Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
-- name    : WernerNondistill_Gamma
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:15.563601+00:00
-- url     : https://prove2.me/theorems/bf6b549a-db01-5a57-8446-590357b814e7
-- title:
--   The polynomials $p_k$ (85)–(86), $r_k(a)=1+(1-a)^k-(1+a)^k$, and the constants $\gamma_k$, $\eta_k$
-- statement:
--   For real $a$:
--   $$p_{2m+1}(a)=1-2\sum_{\ell=0}^{m-1}\binom{2m+1}{2\ell+1}a^{2\ell+1}\quad(85),$$
--   $$p_{2m}(a)=1+2a^{2m}-\sum_{1\le j<m,\ j\text{ odd}}\binom{2m}{j}(2a^j+a^{2m-j})-\mathbb 1\{m\text{ odd}\}\tfrac32\binom{2m}{m}a^m\quad(86),$$
--   and $r_k(a)=1+(1-a)^k-(1+a)^k$. For $k\ge2$, $\gamma_k$ is the zero of $p_k$ in $(0,\frac12]$ (Definition 9.2) and $\eta_k$ the zero of $r_k$ in $(0,1]$. Examples: $p_2=(1-a)(1-2a)$, $p_3=1-6a$, $p_4=1-8a-4a^3+2a^4$, $p_5=1-10a-20a^3$.
--
--   **Formalization Note.** $\gamma_k$ and $\eta_k$ are the suprema of the zero sets of $p_k$ in $(0,\frac12]$ and $r_k$ in $(0,1]$. These sets are bounded, and for $k\ge2$ each is a single point (`gamma_well_defined`), so the supremum is the zero; no value of $\sup\emptyset$ is used for $k\ge2$. $p_k$ is only used for $k\ge2$.
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 9, pp. 15–17

import Mathlib

/-!
# The polynomials `p_k`, `r_k` and the constants `γ_k`, `η_k`

Bharti, Gajjala, Haug, arXiv:2607.24479v1, Sec. 9, pp. 15–17:

* "If `k = 2m + 1 ≥ 3` is odd, set `p_{2m+1}(a) := 1 − 2 ∑_{ℓ=0}^{m−1} C(2m+1, 2ℓ+1) a^{2ℓ+1}` (85).
  If `k = 2m ≥ 2` is even, set
  `p_{2m}(a) := 1 + 2a^{2m} − ∑_{1≤j<m, j odd} C(2m, j)(2a^j + a^{2m−j}) − 1{m odd} (3/2) C(2m, m) a^m`
  (86)."
* "Define `r_k(a) := 1 + (1 − a)^k − (1 + a)^k`. Qi, Gupur, Wu, and Guo proved that if `η_k` is the
  zero of `r_k` in `(0, 1]`, …"
* "Definition 9.2. For `k ≥ 2`, let `γ_k` be the unique zero of `p_k` in `(0, 1/2]`."

**Encoding.** `p_k` and `r_k` are the displayed real polynomial expressions, evaluated at every
real `a`. `p_k` is only used for `k ≥ 2` (for `k ∈ {0, 1}` the formulas are evaluated with `m = 0`
and carry no meaning). `γ_k` and `η_k` are the suprema of the zero sets of `p_k` in `(0, 1/2]` and of
`r_k` in `(0, 1]`: these sets are bounded, and for `k ≥ 2` each is a single point (the milestone
`gamma_well_defined` states it for `γ_k`), so the supremum is that zero and no default value of
`sSup ∅` is ever used for `k ≥ 2`.
-/

namespace WernerNondistill

/-- The polynomial `p_k` of Eqs. (85) (odd `k = 2m+1`) and (86) (even `k = 2m`). -/
noncomputable def pPoly (k : ℕ) (a : ℝ) : ℝ :=
  if Odd k then
    1 - 2 * ∑ l ∈ Finset.range (k / 2), (k.choose (2 * l + 1) : ℝ) * a ^ (2 * l + 1)
  else
    1 + 2 * a ^ k
      - ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * (2 * a ^ j + a ^ (k - j))
      - (if Odd (k / 2) then (3 / 2 : ℝ) * (k.choose (k / 2) : ℝ) * a ^ (k / 2) else 0)

/-- `r_k(a) := 1 + (1 − a)^k − (1 + a)^k` (p. 16). -/
def rPoly (k : ℕ) (a : ℝ) : ℝ :=
  1 + (1 - a) ^ k - (1 + a) ^ k

/-- `γ_k` (Definition 9.2): the zero of `p_k` in `(0, 1/2]`, written as the supremum of the zero set
there (a single point for `k ≥ 2`). -/
noncomputable def gamma (k : ℕ) : ℝ :=
  sSup {a : ℝ | a ∈ Set.Ioc 0 (1 / 2) ∧ pPoly k a = 0}

/-- `η_k` (p. 16): the zero of `r_k` in `(0, 1]`, written as the supremum of the zero set there
(a single point for `k ≥ 2`). -/
noncomputable def eta (k : ℕ) : ℝ :=
  sSup {a : ℝ | a ∈ Set.Ioc 0 1 ∧ rPoly k a = 0}

end WernerNondistill


