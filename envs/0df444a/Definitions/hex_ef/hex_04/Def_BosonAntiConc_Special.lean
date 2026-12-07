-- Prove2me | Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
-- name    : BosonAntiConc_Special
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:42.880964+00:00
-- url     : https://prove2.me/theorems/ef046965-7cb9-51ba-82a3-fc6ac08efde4
-- title:
--   Pochhammer symbol, terminating ${}_2F_1$, the terms $T_k$ and the Dawson function $D_+$
-- statement:
--   1. **Pochhammer symbol** (p. 48): $(x)_p=x(x+1)\cdots(x+p-1)$, $(x)_0=1$.
--   2. **Terminating hypergeometric function** (Eq. (E31)): for $k\in\mathbb N$,
--   $${}_2F_1(-k,a;b;z)=\sum_{p=0}^{k}(-1)^p\binom{k}{p}\frac{(a)_p}{(b)_p}z^p .$$
--   3. **Terms of the collision probability** (Eq. (E77)): $T_k=\dfrac{(m+k-1)_k}{(m+n)_k}\,{}_2F_1(-k,n-k+1;2-m-2k;-1)$.
--   4. **Dawson function** (Eq. (E105)): $D_+(y)=\dfrac12\displaystyle\int_0^{\infty}e^{-t^2/4}\sin(yt)\,dt$.
--
--   These are the special functions in which the closed form (Theorem 6), its Beta-moment form (Proposition 11) and its asymptotics (Theorem 7) are written.
--
--   **Formalization Note** The printed summand of (E31) reads $(b)_p/(c)_p$; no $c$ occurs in ${}_2F_1(-k,a;b;z)$ and the paper's own expansion (E82) uses $(a)_p/(b)_p$, which is the definition used here. (E31) says "for any positive integer $k$" but the sum (E30) starts at $k=0$, where the empty-index series is $1$; the definition covers every $k\in\mathbb N$. Real division by a vanishing $(b)_p$ returns $0$ in Lean; in the mission's uses ($b=2-m-2k$, $p\le k$, $m\ge1$) no denominator vanishes.
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, p. 48 (Eqs. (E30)–(E31)), p. 51 (Eq. (E77)), p. 53 (Eq. (E105))

import Mathlib

/-!
# Pochhammer symbols, the terminating hypergeometric function, the terms `T_k` and the Dawson
function

Mhiri, Thomas, Monbroussou, Chabaud, Holmes, Kashefi, *Boson sampling beyond the dilute regime:
second moments and anti-concentration*, arXiv:2604.14323v1:
Eqs. (E30)–(E31), pp. 47–48 (Pochhammer symbol, `₂F₁`); Eq. (E77), p. 51 (`T_k`);
Eq. (E105), p. 53 (Dawson function `D₊`).
-/

noncomputable section

namespace BosonAntiConc

/-- The rising **Pochhammer symbol** `(x)_p = x(x+1)⋯(x+p−1)`, `(x)_0 = 1` (p. 48). -/
def poch (x : ℝ) (p : ℕ) : ℝ := (ascPochhammer ℝ p).eval x

/-- The **terminating hypergeometric function**
`₂F₁(−k, a; b; z) = Σ_{p=0}^{k} (−1)^p C(k,p) (a)_p/(b)_p z^p` (Eq. (E31), p. 48, with the printed
`(b)_p/(c)_p` read as `(a)_p/(b)_p`, and for every `k ∈ ℕ`, where `k = 0` gives `1`). -/
def hyp2F1 (k : ℕ) (a b z : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (k + 1), (-1 : ℝ) ^ p * (Nat.choose k p : ℝ) * poch a p / poch b p * z ^ p

/-- The **terms** `T_k = (m+k−1)_k/(m+n)_k · ₂F₁(−k, n−k+1; 2−m−2k; −1)` of the closed form of
`P₂(m,n)` (Eq. (E77), p. 51), `0 ≤ k ≤ n`. -/
def Tk (m n k : ℕ) : ℝ :=
  poch ((m : ℝ) + k - 1) k / poch ((m : ℝ) + n) k *
    hyp2F1 k ((n : ℝ) - k + 1) (2 - (m : ℝ) - 2 * k) (-1)

/-- The **Dawson function** `D₊(y) = ½ ∫_0^∞ exp(−t²/4) sin(yt) dt` (Eq. (E105), p. 53). -/
def dawson (y : ℝ) : ℝ :=
  (1 / 2) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 4) * Real.sin (y * t)

end BosonAntiConc


