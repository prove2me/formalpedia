-- Prove2me | Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
-- name    : StableFairRandom_Choice
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:30:31.851359+00:00
-- url     : https://prove2.me/theorems/019507aa-900d-5525-8cdd-ffbea11654a0
-- title:
--   Boxes, unit vectors, deterministic and fractional choice correspondences
-- statement:
--   For a finite coordinate set $E$ and $q\in\mathbb Z_{++}$:
--
--   1. $\chi_a$ is the unit vector of coordinate $a$ and $\chi_\varnothing=0$ (p. 5); the outside option $\varnothing$ is `none : Option E`.
--   2. The box $\{0,1,\dots,q\}^E$ and the condition $\mathrm{dom}(h)\subseteq\{0,\dots,q\}^E$, where $\mathrm{dom}(h)=\{t: h(t)>-\infty\}$.
--   3. For a matrix $x$ indexed by $I\times J$, the column $x_j=(x_{ij})_{i\in I}$ (firm $j$'s bundle).
--   4. **Deterministic choice** (pp. 5, 15): $\mathcal C_h(s)=\arg\max\{h(t): t\in\mathbb Z^E_+,\ t\le s\}$, all maximizers included.
--   5. **Fractional choice** (pp. 6, 15): $\bar C_h(x)=\arg\max\{\bar h(y): y\in\mathbb R^E_+,\ y\le x\}$, with $\bar h$ the concave closure of eq. (1) (the published `ConstrainedTrading.concaveExt`).
--
--   **Formalization Note** Valuations are $h:\mathbb Z^E\to\mathbb R\cup\{-\infty\}$ as `(E → ℤ) → WithBot ℝ`. When $h(0)>-\infty$, $\bar C_h(x)$ is also the set $C(x)$ of Section 3.2, which the paper writes with $y\in\mathrm{dom}\,\bar g$ instead of $y\ge 0$: since $\mathrm{dom}\,\bar g=\mathrm{conv}\,\mathrm{dom}\,g\subseteq[0,q]^E$ and $0$ has finite value, both sets of maximizers coincide.
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Sections 2.1–2.3 and 4.1, pp. 5, 6, 15

import Mathlib
import Definitions.hex_71.hex_64.Def_ConstrainedTrading_concaveExt

/-!
# Boxes, unit vectors and the choice correspondences of a valuation

Imamura and Kawase, *Stable and Fair Random Allocations in a Two-Sided Discrete-Concave
Market*, arXiv:2606.18574v2: Section 2.1 (p. 5), Section 2.2 (p. 5), Section 2.3 (p. 6) and
Section 4.1 (p. 15).
-/

namespace StableFairRandom

open ConstrainedTrading

/-- The vector `χ_a` of the paper (p. 5) with the convention `χ_∅ = 0`: `none` plays the
outside option `∅`, `some a` the unit vector of coordinate `a`. -/
noncomputable def chiOpt {E : Type*} [DecidableEq E] : Option E → E → ℝ
  | none => 0
  | some a => Pi.single a 1

/-- The integer box `{0, 1, …, q}^E` (p. 5): `t ∈ {0,…,q}^E`. -/
def InBox (q : ℕ) {E : Type*} (t : E → ℤ) : Prop :=
  ∀ e, 0 ≤ t e ∧ t e ≤ (q : ℤ)

/-- `dom(h) ⊆ {0, 1, …, q}^E`, where `dom(h) = {t : h(t) > −∞}` (p. 5). -/
def DomInBox (q : ℕ) {E : Type*} (h : (E → ℤ) → WithBot ℝ) : Prop :=
  ∀ t, h t ≠ ⊥ → InBox q t

/-- The column of a matrix indexed by `I × J`: firm `j`'s bundle `x_j = x|_{A_j}`
(p. 5), with `A_j = I × {j}` identified with `I`. -/
def col {I J α : Type*} (x : I → J → α) (j : J) : I → α := fun i => x i j

/-- **Deterministic choice correspondence** (Section 2.2, p. 5; Section 4.1, p. 15):
`𝒞_h(s) = argmax {h(t) : t ∈ ℤ^E_+, t ≤ s}`, every maximizer included. -/
def detChoice {E : Type*} (h : (E → ℤ) → WithBot ℝ) (s : E → ℤ) : Set (E → ℤ) :=
  {t | 0 ≤ t ∧ t ≤ s ∧ ∀ t' : E → ℤ, 0 ≤ t' → t' ≤ s → h t' ≤ h t}

/-- **Fractional choice correspondence** (Section 2.3, p. 6; Section 4.1, p. 15):
`C̄_h(x) = argmax {h̄(y) : y ∈ ℝ^E_+, y ≤ x}`, where `h̄` is the concave closure of eq. (1),
here the published `ConstrainedTrading.concaveExt h` (an `EReal` supremum over finite convex
representations by integer points; `−∞` outside `conv dom h`).

**Formalization Note.** For a valuation with finite domain the supremum `concaveExt h y` is
attained and is the paper's maximum over `μ ∈ Δ(dom h)` with mean `y`; when `h(0) > −∞` every
maximizer has finite value, so this is also the set `C(x)` of Section 3.2 (p. 10), written there
with `y ∈ dom(ḡ)` instead of `y ≥ 0` (`dom ḡ = conv dom g ⊆ [0,q]^E`). -/
def fracChoice {E : Type*} (h : (E → ℤ) → WithBot ℝ) (x : E → ℝ) : Set (E → ℝ) :=
  {y | 0 ≤ y ∧ y ≤ x ∧ ∀ y' : E → ℝ, 0 ≤ y' → y' ≤ x → concaveExt h y' ≤ concaveExt h y}

end StableFairRandom


