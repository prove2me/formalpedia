-- Prove2me | Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
-- name    : RandomizedPF_WordExpansion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:18.354587+00:00
-- url     : https://prove2.me/theorems/eeb6bea3-2a20-5d93-bba8-ce56cf0f7cda
-- title:
--   Taylor expansion by words: $s$-th order terms, nondegenerate and degenerate terms
-- statement:
--   Expanding each exponential $\exp(c\lambda H_m)=\sum_r (c\lambda)^rH_m^r/r!$ of a product formula and multiplying out gives $\sum_s\lambda^s\sum_{m\in[L]^s}\alpha_m H_{m_1}\cdots H_{m_s}$. The coefficient $\alpha_m$ of a word $m$ is computed formally, as in the free algebra on $L$ noncommuting letters: for a formula $e^{cX_j}F'$, the first factor contributes $c^r/r!$ for every prefix $j^r$ of $m$ and the rest of $m$ comes from $F'$; the empty formula has coefficient $1$ on the empty word.
--
--   - $V(\lambda)$ has coefficient $1/s!$ on every word of length $s$ (Eq. (34)); an average $\frac1{L!}\sum_\sigma F_\sigma$ has the averaged coefficients.
--   - The **$s$-th order term** of coefficients $\alpha$ at $H$ is $\sum_{m\in[L]^s}\alpha_m\lambda^sH_{m_1}\cdots H_{m_s}$; for $\alpha=$ (coefficients of $V$) $-$ (coefficients of $W$) it is the **$s$-th order error** of the approximation $V-W$.
--   - The **$s$-th order nondegenerate term** (Eq. (23)) is the same sum over words $m_1,\dots,m_s$ that are pairwise different; the **degenerate term** is the sum over the other words.
--   - $\sum_{m_1,\dots,m_s\text{ pairwise different}}H_{m_1}\cdots H_{m_s}$ is written `injWordSum H s`.
-- source:
--   A. M. Childs, A. Ostrander, Y. Su, Faster quantum simulation by randomization, arXiv:1805.08385v2, Eq. (23) p. 7, proof of Lemma 2 pp. 7-8, Eq. (34) p. 9

import Mathlib
import Definitions.hex_25.hex_c2.Def_RandomizedPF_ProductFormulas

set_option autoImplicit false

/-!
# Taylor expansion by words: s-th order terms, nondegenerate and degenerate parts

Childs, Ostrander, Su, arXiv:1805.08385v2, Eq. (23) (p. 7), proof of Lemma 2 (pp. 7–8),
Eq. (34) (p. 9).

Expanding every exponential `exp(cλH_m) = ∑_r (cλ)^r H_m^r / r!` of a product formula and
multiplying out writes the product as `∑_s λ^s ∑_{m ∈ [L]^s} α_m H_{m_1} ⋯ H_{m_s}`. The
coefficients `α_m` are computed formally, i.e. word by word as in the free algebra on `L`
noncommuting letters (the paper's proof of Lemma 2 counts exactly these selections). A
*series* is the function `word ↦ α_word`.

* `formulaCoeff F w`: the coefficient of the word `w` in the expansion of the formula `F`: the
  first factor `exp(cX_j)` contributes `c^m/m!` for a prefix `j^m` of `w`, the rest of `w` comes
  from the remaining factors.
* `idealCoeff w = 1/s!` for every word of length `s`: `V(λ) = ∑_s λ^s (∑_j H_j)^s / s!` (Eq. (34)).
* `avgCoeff F`: the coefficients of the average `(1/L!) ∑_σ F_σ(λ)`.
* `orderTerm H a λ s = ∑_{m ∈ [L]^s} α_m λ^s H_{m_1} ⋯ H_{m_s}`, the `s`-th order term of the
  series `a` evaluated at the matrices `H`; for `a = idealCoeff − b` it is the `s`-th order error
  of the approximation.
* `nondegTerm` (Eq. (23)) restricts the sum to words with pairwise different letters, and
  `degenTerm` to the other words.
* `injWordSum H s = ∑_{m_1, …, m_s pairwise different} H_{m_1} ⋯ H_{m_s}`.
-/

noncomputable section

open scoped Matrix Nat

namespace RandomizedPF

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Coefficients `word ↦ α_word` of a formal power series in `L` noncommuting letters. -/
abbrev Series (L : ℕ) := List (Fin L) → ℂ

/-- The coefficient of the word `w` in the formal expansion of the product formula `F`: for
`F = exp(c X_j) · F'`, the first factor contributes `c^m/m!` for every prefix `j^m` of `w`. -/
def formulaCoeff {L : ℕ} : Formula L → Series L
  | [] => fun w => if w = [] then 1 else 0
  | f :: F => fun w => ∑ m ∈ Finset.range (w.length + 1),
      if w.take m = List.replicate m f.2 then f.1 ^ m / (m ! : ℂ) * formulaCoeff F (w.drop m)
      else 0

/-- The coefficients of `V(λ) = exp(λ ∑_j H_j)`: `1/s!` for every word of length `s` (Eq. (34)). -/
def idealCoeff {L : ℕ} : Series L :=
  fun w => 1 / (w.length ! : ℂ)

/-- The coefficients of the average `(1/L!) ∑_{σ ∈ Sym(L)} F_σ` of a permutation-indexed family
of formulas. -/
def avgCoeff {L : ℕ} (F : Equiv.Perm (Fin L) → Formula L) : Series L :=
  fun w => (L ! : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin L), formulaCoeff (F σ) w

/-- The product `H_{m_1} ⋯ H_{m_s}` of a word `m : Fin s → Fin L`, in order. -/
def wordProd {L s : ℕ} (H : Fin L → Matrix n n ℂ) (m : Fin s → Fin L) : Matrix n n ℂ :=
  (List.ofFn fun i => H (m i)).prod

/-- The `s`-th order term `∑_{m ∈ [L]^s} α_m λ^s H_{m_1} ⋯ H_{m_s}` of the series `a`. -/
def orderTerm {L : ℕ} (H : Fin L → Matrix n n ℂ) (a : Series L) (lam : ℂ) (s : ℕ) :
    Matrix n n ℂ :=
  ∑ m : Fin s → Fin L, (a (List.ofFn m) * lam ^ s) • wordProd H m

open Classical in
/-- The `s`-th order nondegenerate term (Eq. (23)): the part of the `s`-th order term over words
`m_1, …, m_s` that are pairwise different. -/
def nondegTerm {L : ℕ} (H : Fin L → Matrix n n ℂ) (a : Series L) (lam : ℂ) (s : ℕ) :
    Matrix n n ℂ :=
  ∑ m : Fin s → Fin L with Function.Injective m, (a (List.ofFn m) * lam ^ s) • wordProd H m

open Classical in
/-- The `s`-th order degenerate term: the part of the `s`-th order term over words with a
repeated letter. -/
def degenTerm {L : ℕ} (H : Fin L → Matrix n n ℂ) (a : Series L) (lam : ℂ) (s : ℕ) :
    Matrix n n ℂ :=
  ∑ m : Fin s → Fin L with ¬ Function.Injective m, (a (List.ofFn m) * lam ^ s) • wordProd H m

open Classical in
/-- `∑_{m_1, …, m_s pairwise different} H_{m_1} ⋯ H_{m_s}`. -/
def injWordSum {L : ℕ} (H : Fin L → Matrix n n ℂ) (s : ℕ) : Matrix n n ℂ :=
  ∑ m : Fin s → Fin L with Function.Injective m, wordProd H m

end RandomizedPF


