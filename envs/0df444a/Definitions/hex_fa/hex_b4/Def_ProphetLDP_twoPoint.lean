-- Prove2me | Definitions.hex_fa.hex_b4.Def_ProphetLDP_twoPoint
-- name    : ProphetLDP_twoPoint
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:44.067483+00:00
-- url     : https://prove2.me/theorems/fab46e96-cd2f-5cf2-875e-bab9ce337e92
-- title:
--   Two-point laws, the instance X^q (Proposition 5.3) and the long shot L_α (Lemma 6.5)
-- statement:
--   `twoPoint p v` is the law of a variable equal to $v$ with probability $p$ and $0$ otherwise.
--   `Xq ε n q` lists the laws of $X^q$ (Proposition 5.3): $X^q_n=1$ a.s. and, for $i\in[n-1]$, $X^q_i=1+e^{-\varepsilon}\frac{1-q}{q}$ with probability $q$ and $0$ with probability $1-q$.
--   `longShot α a` is the law of $L_\alpha$ (Lemma 6.5): the value $a/\alpha$ with probability $\alpha$, else $0$, used with $a=\mathcal W_\varepsilon(X_{n-1},X_n)$.
--
--   **Formalization Note.** These are probability laws for $p,q,\alpha\in[0,1]$; the theorems use $q\in(0,1)$ and $\alpha\in(0,\tfrac12)$. Values are in $\mathbb R_{\ge0}$ (`toNNReal` of non-negative reals, and of a finite $a/\alpha$).
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 5.3, p. 12; Lemma 6.5, p. 17

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# The paper's extremal instances: two-point laws, `X^q` and the long shot `L_α`

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, Proposition 5.3, p. 12 (PDF 13); Lemma 6.5, p. 17 (PDF 18).

Proposition 5.3: "`X^q_n = 1` a.s. and for `i ∈ [n − 1]`, `X^q_i = 1 + e^{−ε}(1−q)/q` with probability `q`, `0` with
probability `1 − q`." Lemma 6.5: "`L_α = W_ε(X_{n−1}, X_n)/α` with probability `α`, `0` otherwise."

**Formalization Note.**
* `twoPoint p v` is the law of a variable equal to `v` with probability `p` and to `0` with
  probability `1 − p`; it is a probability law for `p ∈ [0, 1]` (the theorems use `q ∈ (0, 1)`,
  `α ∈ (0, 1/2)`).
* `Xq ε n q` lists the laws of `X^q_1, …, X^q_n` (0-based: position `n − 1` is `X^q_n = 1`).
* `longShot α a` is the law of `L_α` with `a = W_ε(X_{n−1}, X_n)`: the value `a/α` with probability `α`.
  The value `a` is finite in every use (it is at most `E[X_{n−1}] + E[X_n]`); `toNNReal` only fixes the
  type.
-/

/-- The law of a variable equal to `v` with probability `p` and to `0` otherwise. -/
noncomputable def twoPoint (p : ℝ) (v : ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal p • Measure.dirac v + ENNReal.ofReal (1 - p) • Measure.dirac 0

/-- The instance `X^q` of Proposition 5.3: `X^q_n = 1`, and `X^q_i = 1 + e^{−ε}(1 − q)/q` with
probability `q` (else `0`) for `i < n`. -/
noncomputable def Xq (ε : ℝ) (n : ℕ) (q : ℝ) : Fin n → Measure ℝ≥0 :=
  fun i => if i.val + 1 = n then Measure.dirac 1
    else twoPoint q (Real.toNNReal (1 + Real.exp (-ε) * (1 - q) / q))

/-- The long shot `L_α` of Lemma 6.5: the value `a / α` with probability `α`, else `0`. -/
noncomputable def longShot (α : ℝ) (a : ℝ≥0∞) : Measure ℝ≥0 :=
  twoPoint α (a / ENNReal.ofReal α).toNNReal

end ProphetLDP


