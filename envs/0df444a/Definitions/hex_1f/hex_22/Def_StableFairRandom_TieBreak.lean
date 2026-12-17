-- Prove2me | Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak
-- name    : StableFairRandom_TieBreak
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:43.597078+00:00
-- url     : https://prove2.me/theorems/1f22dbaa-9e6c-5948-8214-978d34ffc023
-- title:
--   Lorenz dominance and the induced choice function $\widetilde C$
-- statement:
--   For $g:\mathbb Z^A\to\mathbb R\cup\{-\infty\}$ (Section 3.2, p. 10), with $C(x)=\arg\max\{\bar g(y): 0\le y\le x\}$:
--
--   * $y^{\uparrow}$ lists the coordinates of $y$ in nondecreasing order; $y$ **Lorenz-dominates** $z$ if $\sum_{\ell\le r}y^{\uparrow}_\ell\ge\sum_{\ell\le r}z^{\uparrow}_\ell$ for $r=1,\dots,|A|$; $b$ is **Lorenz-dominant** in $S$ if $b\in S$ Lorenz-dominates every element of $S$.
--   * The tie-breaking objective $d(y)=\sum_{a}(q-y_a)^2$.
--   * The **induced choice function** $\widetilde C(x)$ is the Lorenz-dominant element of $C(x)$.
--   * The **AG-market** $(I,J,(\widetilde C_k))$ of a market (Section 3.3, p. 11): $\widetilde C_k$ is this construction with $g=v_k$.
--
--   **Formalization Note** $\widetilde C(x)$ is selected by `Classical.choose` among the Lorenz-dominant elements of $C(x)$ when one exists, and is $0$ otherwise. Proposition 3.5 (a milestone of this mission, not an assumption) shows that for every $x\in\mathbb R^A_+$ there is exactly one, so the selection is the paper's $\widetilde C(x)$ and the junk branch never applies on $\mathbb R^A_+$.
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Section 3.2 and Section 3.3, pp. 10–11

import Mathlib
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale

/-!
# Lorenz tie-breaking and the induced choice functions `C̃`

Imamura and Kawase, arXiv:2606.18574v2, Section 3.2 (p. 10) and Section 3.3 (p. 11: the
AG-market `(I, J, (C̃_k)_{k ∈ I ∪ J})`).

**Formalization Note.**
* `y↑` is the list of the coordinates of `y` sorted nondecreasingly (`Multiset.sort`).
* `y` Lorenz-dominates `z` iff `Σ_{ℓ ≤ r} y↑_ℓ ≥ Σ_{ℓ ≤ r} z↑_ℓ` for `r = 1, …, |A|`.
* `C(x)` of Section 3.2 is `fracChoice g x` (argmax of `ḡ` over `0 ≤ y ≤ x`).
* `C̃(x)` is the Lorenz-dominant element of `C(x)`. It is selected by `Classical.choose` when a
  Lorenz-dominant element exists and is `0` otherwise; that a Lorenz-dominant element exists
  and is unique for every `x ∈ ℝ^A_+` (so the junk branch never fires there and the selection
  is the paper's) is Proposition 3.5, a milestone, not an assumption.
* `d(y) = Σ_a (q − y_a)²` is `tieD q y`.
-/

namespace StableFairRandom

/-- `y↑`: the coordinates of `y` sorted in nondecreasing order (p. 10). -/
noncomputable def sortUp {E : Type*} [Fintype E] (y : E → ℝ) : List ℝ :=
  (Finset.univ.val.map y).sort (· ≤ ·)

/-- **Lorenz dominance** (p. 10): `y` Lorenz-dominates `z` iff
`Σ_{ℓ=1}^r y↑_ℓ ≥ Σ_{ℓ=1}^r z↑_ℓ` for `r = 1, …, |A|`. -/
def LorenzDominates {E : Type*} [Fintype E] (y z : E → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card E → ((sortUp z).take r).sum ≤ ((sortUp y).take r).sum

/-- `b` is a **Lorenz-dominant** element of `S` (p. 10): `b ∈ S` Lorenz-dominates every
element of `S`. -/
def IsLorenzDominantIn {E : Type*} [Fintype E] (S : Set (E → ℝ)) (b : E → ℝ) : Prop :=
  b ∈ S ∧ ∀ y ∈ S, LorenzDominates b y

/-- The tie-breaking objective `d(y) = Σ_{a ∈ A} (q − y_a)²` (p. 10). -/
def tieD {E : Type*} [Fintype E] (q : ℕ) (y : E → ℝ) : ℝ :=
  ∑ a, ((q : ℝ) - y a) ^ 2

/-- The **induced choice function** `C̃` of a valuation `g` (p. 10): `C̃(x)` is the
Lorenz-dominant fractional bundle of `C(x) = argmax {ḡ(y) : 0 ≤ y ≤ x}` (junk value `0` if
there is none; Proposition 3.5 shows there is exactly one for every `x ∈ ℝ^A_+`). -/
noncomputable def inducedChoice {E : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (x : E → ℝ) : E → ℝ :=
  open Classical in
  if h : ∃ b, IsLorenzDominantIn (fracChoice g x) b then h.choose else 0

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The **AG-market** `(I, J, (C̃_k)_{k ∈ I ∪ J})` of a market (Section 3.3, p. 11): each
agent's choice function is the one induced by her valuation, `C̃_k` with `g = v_k`. -/
noncomputable def Market.agMarket (M : Market I J) : AGMarket I J where
  CW := fun i => inducedChoice (M.vW i)
  CF := fun j => inducedChoice (M.vF j)

end StableFairRandom


