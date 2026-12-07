-- Prove2me | Definitions.hex_7c.hex_7f.Def_QCEquivAnd_Gamma2
-- name    : QCEquivAnd_Gamma2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:03.551024+00:00
-- url     : https://prove2.me/theorems/7c7fc6f9-7984-5d0f-b124-e52b5249678e
-- title:
--   The $\gamma_2$ norm, the approximate $\gamma_2$ norm $\tilde\gamma_2$ and the approximate rank
-- statement:
--   Let $X,Y$ be finite and $F:X\times Y\to\{0,1\}$ with communication matrix $M_F$. A **combinatorial rectangle** is $R(x,y)=g(x)h(y)$ with $g:X\to\{0,1\}$, $h:Y\to\{0,1\}$.
--
--   1. For a real $X\times Y$ matrix $A$,
--   $$\gamma_2(A)=\min\Bigl\{\sum_i|\alpha_i|:\ A=\sum_i\alpha_iR_i,\ R_i\text{ rectangles}\Bigr\}.$$
--   2. The **approximate $\gamma_2$ norm** is $\tilde\gamma_2(F)=\min\{\gamma_2(A):\ \|A-M_F\|_\infty\le 1/3\}$.
--   3. The **approximate rank** is $\widetilde{\mathrm{rank}}(F)=\min\{\mathrm{rank}_{\mathbb R}(A):\ \|A-M_F\|_\infty\le1/3\}$.
--
--   $\log\tilde\gamma_2$ lower-bounds bounded-error quantum communication; Theorem 1.3 lower-bounds it by sparsity.
--
--   **Formalization Note** The $\gamma_2$ norm is the rectangle-based norm of Definition 2.5 with $0/1$ rectangles, not the factorization norm of Remark 2.6. Minima are infima (`sInf`) over nonempty sets bounded below; on finite $X,Y$ they are attained.
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 9, Definition 2.5; p. 4 (approximate rank)

import Mathlib
import Definitions.hex_58.hex_31.Def_QCEquivAnd_Comm

/-!
# The γ2 norm, the approximate γ2 norm and the approximate rank

arXiv:2606.03249v1, Definition 2.5, p. 9 (γ2 and γ~2, rectangle-based), Section 1.1, p. 4
(approximate rank).
-/

noncomputable section

namespace QCEquivAnd

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `A = Σ_{i<N} α_i R_i` with combinatorial rectangles `R_i(x, y) = g_i(x) h_i(y)`,
`g_i : X → {0,1}`, `h_i : Y → {0,1}`. -/
def IsRectDecomp (A : Matrix X Y ℝ) {N : ℕ} (α : Fin N → ℝ) (g : Fin N → X → Bool)
    (h : Fin N → Y → Bool) : Prop :=
  ∀ x y, A x y = ∑ i, α i * (bit (g i x) * bit (h i y))

/-- The γ2 norm (Definition 2.5): `γ2(A) = min{Σ_i |α_i| : A = Σ_i α_i R_i}` over finite
decompositions into combinatorial rectangles (0/1 rectangles, not the factorization norm). -/
def gamma2 (A : Matrix X Y ℝ) : ℝ :=
  sInf {w : ℝ | ∃ (N : ℕ) (α : Fin N → ℝ) (g : Fin N → X → Bool) (h : Fin N → Y → Bool),
    IsRectDecomp A α g h ∧ w = ∑ i, |α i|}

/-- The approximate γ2 norm `γ~2(F) = γ2^{1/3}(F) = min{γ2(A) : ‖A − M_F‖_∞ ≤ 1/3}`
(Definition 2.5, p. 9). -/
def gamma2Approx (F : X → Y → Bool) : ℝ :=
  sInf {w : ℝ | ∃ A : Matrix X Y ℝ, (∀ x y, |A x y - commMatrix F x y| ≤ 1 / 3) ∧ w = gamma2 A}

/-- The approximate rank `rank~(F) = min{rank_ℝ A : ‖A − M_F‖_∞ ≤ 1/3}` (p. 4). -/
def approxRank (F : X → Y → Bool) : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix X Y ℝ, (∀ x y, |A x y - commMatrix F x y| ≤ 1 / 3) ∧ A.rank = r}

end QCEquivAnd


