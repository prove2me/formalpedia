-- Prove2me | Definitions.hex_43.hex_df.Def_QED_M032_Offline
-- name    : QED_M032_Offline
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-02T21:52:12.08169+00:00
-- url     : https://prove2.me/theorems/43dfb6a0-4ea9-504b-843d-4de2af9dfeb8
-- title:
--   QED-M032: exact leaf-count exponents and the fixed-saving thin-product form
-- statement:
--   **The exact leaf-count exponents and the fixed-saving form of the offline thin-product theorem.**
--
--   Let $H(x) = -x\ln x - (1-x)\ln(1-x)$ be the binary entropy, and define, for $c>1$ and $0\le y\le 1$,
--   $$
--   f(y) = H(y) + y\ln 4 - \tfrac12\ln 2,
--   \qquad
--   b_c(y) = c\left(H\!\left(\frac{1-y}{c}\right) - H\!\left(\frac1c\right)\right) + y\ln 4,
--   $$
--   $$
--   A(c) = c\ln 5 - \tfrac12\left(c\,H(1/c) + (c-1)\ln 4\right).
--   $$
--   These are the three exponent functions of the exact leaf count in Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, Theorem 5.1 and equation (1). The function $f$ bounds the number of leaves of the squared five-term tensor, $b_c$ bounds the number of leaves with few $P_0$ terms, and $A$ bounds the cost of the encodings and of the tiling.
--
--   The paper chooses $c$ and $y$ with $f(y)<0$ and $b_c(y)<0$, sets $g = -\max\{f(y), b_c(y)\} > 0$, and chooses $\gamma>0$ with $\gamma < g/(2\ln 2)$ and $A(c) + \gamma\ln 2 < (\ln 2)/\varepsilon$. Under these hypotheses the pruned five-term recursion runs in $O(N^2/D^\gamma)$ steps.
--
--   `GoodWith ε γ` is the body of `Good ε` with the saving exponent $\gamma$ fixed: for every entry-size exponent $K$, some deterministic word-RAM algorithm computes the requested entries of an $N\times D$ by $D\times N$ integer product with $1\le D\le N^\varepsilon$ and entries of absolute value at most $N^K$ in $O(N^2/D^\gamma)$ steps. Thus `Good ε` is definitionally `∃ γ, GoodWith ε γ`.
--
--   **Formalization Note.** The definitions `H`, `f`, `b`, `A` and `GoodWith` live in the namespace `OpenProblems.QEDM032`; `GoodWith` is stated using `WRSolvesIn` and `ThinProd` from the shared QED-M032 word-RAM block (`Definitions.Def_QED_M032`).
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1, equation (1) and the paragraph 'The constant', pp. 14-16; building on Majdoddin, arXiv:2610.17420, Lemma 6.1.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032

/-!
# QED-M032: the exact leaf-count constant for the offline thin-product theorem

The offline thin-product theorem of Tomar, *Which Fine-Grained Lower Bounds Survive the
Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1),
Section 5, Theorem 5.1, proves that every `ε < εex` is good, where `εex` is the constant
of the exact leaf count of Majdoddin (arXiv:2610.17420, Lemma 6.1).

The proof of Theorem 5.1 depends on the following real functions, with `H` the binary
entropy:

* `H x = -x log x - (1 - x) log (1 - x)`,
* `f y = H y + y log 4 - (1/2) log 2`,
* `b c y = c (H ((1 - y) / c) - H (1 / c)) + y log 4`,
* `A c = c log 5 - (c H (1 / c) + (c - 1) log 4) / 2`.

The paper chooses `c` and `y` with `f y < 0` and `b c y < 0`, sets
`g = -max {f y, b c y}`, and then chooses `γ > 0` with `γ < g / (2 log 2)` and
`A c + γ log 2 < log 2 / ε`. Under these hypotheses the pruned five-term recursion runs
in `O(N² / D^γ)` steps.

`GoodWith ε γ` is the body of `Good ε` at the fixed saving exponent `γ`; thus
`Good ε` is `∃ γ, GoodWith ε γ` by definition.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- The binary entropy `H x = -x log x - (1 - x) log (1 - x)`. -/
def H (x : ℝ) : ℝ := -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- `f y = H y + y log 4 - (1/2) log 2`, the exponent that governs the number of leaves
of the squared run. -/
def f (y : ℝ) : ℝ := H y + y * Real.log 4 - (1 / 2) * Real.log 2

/-- `b c y = c (H ((1 - y) / c) - H (1 / c)) + y log 4`, the exponent that governs the
number of leaves with few `P₀` terms. -/
def b (c y : ℝ) : ℝ := c * (H ((1 - y) / c) - H (1 / c)) + y * Real.log 4

/-- `A c = c log 5 - (c H (1 / c) + (c - 1) log 4) / 2`, the exponent that governs the
cost of the encodings and of the tiling. -/
def A (c : ℝ) : ℝ := c * Real.log 5 - (c * H (1 / c) + (c - 1) * Real.log 4) / 2

/-- `GoodWith ε γ` is the body of `Good ε` with the saving exponent `γ` fixed: every
entry-size exponent `K` admits a deterministic word-RAM algorithm for the thin-product
problem with `D ≤ N^ε` that runs in `O(N² / D^γ)` steps. -/
def GoodWith (ε γ : ℝ) : Prop :=
  0 < γ ∧ ∀ K : ℕ,
    WRSolvesIn (ThinProd ε K)
      (fun x : ThinInst ε K => (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ)

end

end OpenProblems.QEDM032


