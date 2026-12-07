-- Prove2me | Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace
-- name    : DaviesMFHeis_Laplace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:44.94845+00:00
-- url     : https://prove2.me/theorems/ab8c3955-69e2-5785-a32e-a6348efa26e9
-- title:
--   The free energy $f_\beta$, the prefactor $g_\beta$, the minimizer $x^*$, $c_\beta$, $x_{\rm infl}$ and the regions of Laplace's method
-- statement:
--   With the binary entropy $H_b(p)=-p\ln p-(1-p)\ln(1-p)$ ($0\ln0=0$):
--
--   1. $f_\beta(x)=-\frac\beta4x^2-H_b\big(\frac{1+x}2\big)$ and $g_\beta(x)=(x+n^{-1})^2(1-x^2+4n^{-1})^{-1/2}e^{(\beta/2)x}$ (Eq. (D.10)–(D.11));
--   2. $x^*$, the minimizer of $f_\beta$ on $[0,1]$ (taken as the least minimizer);
--   3. $c_\beta=\min\{\tilde c_\beta,(1-x^*)/2\}$ with $\tilde c_\beta=\max\{c:f''_\beta(y)\ge\frac12f''_\beta(x^*)\ \forall y\in[x^*-c,x^*+c]\cap[0,1)\}$ for $\beta\ne2$ and the same with $f^{(4)}_\beta$ for $\beta=2$ (Eq. (D.29)–(D.31));
--   4. $R_{\rm Laplace}=[x^*-c_\beta,x^*+c_\beta]\cap[0,1]$, $R_{\rm Right}=[x^*+c_\beta,1]\cap[0,1]$, $R_{\rm Left}=[0,x^*-c_\beta]\cap[0,1]$ (Eq. (D.26)–(D.28));
--   5. $x_{\rm infl}=\sqrt{1-2/\beta}$, the zero of $f''_\beta(x)=-\beta/2+(1-x^2)^{-1}$ for $\beta>2$, and $R^{(1)}_{\rm Left}=[0,n^{-1/2})$, $R^{(2)}_{\rm Left}=[n^{-1/2},x_{\rm infl}]$, $R^{(3)}_{\rm Left}=(x_{\rm infl},x^*-c_\beta]$ (Eq. (D.43)).
--
--   **Formalization Note** $H_b$ is Mathlib's `Real.binEntropy`. In item 3 the minimum with $(1-x^*)/2$ is taken inside the supremum; the admissible $c$ form an interval containing $0$, so the value is the same and no infinite intermediate value occurs (for $\beta<2$, $\tilde c_\beta=+\infty$).
-- source:
--   arXiv:2607.21798v1, Eq. (D.10)–(D.11) p. 38; Eq. (D.22), (D.26)–(D.31) pp. 40–42; Eq. (D.43) and x_infl p. 44; (D.72) p. 48

import Mathlib

open Set

/-!
# The free-energy function `f_β`, the prefactor `g_β` and the regions of Laplace's method

Basso, Bergamaschi, Lin, Ragone, Stubbs, arXiv:2607.21798v1, Appendix D: Eq. (D.10)–(D.11) p. 38,
Eq. (D.26)–(D.31) pp. 41–42, Eq. (D.43) p. 44, footnote 10 p. 14 (binary entropy).

**Formalization Note.** `H_b(p) = −p ln p − (1−p) ln(1−p)` is Mathlib's `Real.binEntropy`
(natural logarithm, `0 · ln 0 = 0`). Derivatives are `deriv` / `iteratedDeriv` of the function on
`ℝ`; `f_β` is smooth on `(−1, 1)`, so these are the one-variable derivatives at every point of `[0, 1)`.
`x*` is the least minimizer of `f_β` on `[0, 1]` (Lemma D.7 shows it is unique). `c_β` is
Eq. (D.29)–(D.31) with the `min` with `(1 − x*)/2` taken inside the supremum: the admissible `c` form
an interval containing `0`, so this is the same number and it never relies on the supremum of an
unbounded set (for `β < 2` the inner maximum of (D.29) is `+∞`). `x_infl = √(1 − 2/β)` is the unique
zero of `f''_β(x) = −β/2 + (1 − x²)^{−1}` in `[0, 1)` when `β > 2`.
-/

namespace DaviesMFHeis

/-- `f_β(x) = −(β/4) x² − H_b((1+x)/2)`, Eq. (D.10). -/
noncomputable def fBeta (β x : ℝ) : ℝ := -(β / 4) * x ^ 2 - Real.binEntropy ((1 + x) / 2)

/-- `g_β(x) = (x + n^{−1})² (1 − x² + 4n^{−1})^{−1/2} e^{(β/2)x}`, Eq. (D.11). -/
noncomputable def gBeta (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (x + 1 / n) ^ 2 / Real.sqrt (1 - x ^ 2 + 4 / n) * Real.exp (β / 2 * x)

/-- The minimizer `x*` of `f_β` on `[0, 1]`, Eq. (D.22). -/
noncomputable def xStar (β : ℝ) : ℝ := sInf {x | x ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fBeta β) (Icc 0 1) x}

/-- The local condition defining `c_β`: `f''_β(y) ≥ ½ f''_β(x*)` (Eq. (D.29), `β ≠ 2`) or
`f^{(4)}_β(y) ≥ ½ f^{(4)}_β(x*)` (Eq. (D.31), `β = 2`). -/
def cCond (β y : ℝ) : Prop :=
  if β = 2 then iteratedDeriv 4 (fBeta β) y ≥ (1 / 2) * iteratedDeriv 4 (fBeta β) (xStar β)
  else iteratedDeriv 2 (fBeta β) y ≥ (1 / 2) * iteratedDeriv 2 (fBeta β) (xStar β)

/-- The constant `c_β = min{ max{c : cCond on [x* − c, x* + c] ∩ [0, 1)}, (1 − x*)/2 }`,
Eq. (D.29)–(D.31). -/
noncomputable def cBeta (β : ℝ) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ c ≤ (1 - xStar β) / 2 ∧
    ∀ y ∈ Icc (xStar β - c) (xStar β + c) ∩ Ico 0 1, cCond β y}

/-- `R_Laplace = [x* − c_β, x* + c_β] ∩ [0, 1]`, Eq. (D.26). -/
noncomputable def RLaplace (β : ℝ) : Set ℝ := Icc (xStar β - cBeta β) (xStar β + cBeta β) ∩ Icc 0 1

/-- `R_Right = [x* + c_β, 1] ∩ [0, 1]`, Eq. (D.27). -/
noncomputable def RRight (β : ℝ) : Set ℝ := Icc (xStar β + cBeta β) 1 ∩ Icc 0 1

/-- `R_Left = [0, x* − c_β] ∩ [0, 1]`, Eq. (D.28). -/
noncomputable def RLeft (β : ℝ) : Set ℝ := Icc 0 (xStar β - cBeta β) ∩ Icc 0 1

/-- The inflection point `x_infl` of `f_β` (`β > 2`): the zero `√(1 − 2/β)` of `f''_β`, p. 44. -/
noncomputable def xInfl (β : ℝ) : ℝ := Real.sqrt (1 - 2 / β)

/-- `R^(1)_Left = [0, n^{−1/2})`, Eq. (D.43). -/
noncomputable def RLeft1 (n : ℕ) : Set ℝ := Ico 0 ((n : ℝ) ^ (-(1 / 2 : ℝ)))

/-- `R^(2)_Left = [n^{−1/2}, x_infl]`, Eq. (D.43). -/
noncomputable def RLeft2 (β : ℝ) (n : ℕ) : Set ℝ := Icc ((n : ℝ) ^ (-(1 / 2 : ℝ))) (xInfl β)

/-- `R^(3)_Left = (x_infl, x* − c_β]`, Eq. (D.43). -/
noncomputable def RLeft3 (β : ℝ) : Set ℝ := Ioc (xInfl β) (xStar β - cBeta β)

end DaviesMFHeis


