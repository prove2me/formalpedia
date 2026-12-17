-- Prove2me | Definitions.hex_d1.hex_7e.Def_IdentifyControl_AffineMatroid
-- name    : IdentifyControl_AffineMatroid
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:44:40.000096+00:00
-- url     : https://prove2.me/theorems/d17ed93b-b7ae-5237-805b-56bd66bdb860
-- title:
--   Affine bases and the matroid $\mathcal A_X$
-- statement:
--   Points $x_0,\dots,x_k\in X$ form an **affine basis** of $X$ if they are affinely independent ($x_1-x_0,\dots,x_k-x_0$ linearly independent) and inclusion-wise maximal with this property: for every $y\in X$ outside the family, $y,x_0,\dots,x_k$ is not affinely independent.
--
--   For $F\subseteq E$ let $A(F):=\{x_i-x_0: i\in[k]\}\cup\{\chi_e: e\in F\}$ and $\mathcal A_X:=\{F\subseteq E: A(F)\text{ is linearly independent}\}$. Linear independence is that of the indexed family of the $k$ difference vectors and the $|F|$ unit vectors, so a coincidence $x_i-x_0=\chi_e$ counts as a dependence.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, §2, p. 5 (PDF 6); §3.1, p. 6 (PDF 7)

import Mathlib

set_option autoImplicit false

namespace IdentifyControl

/-- **Affine basis** of `X` (arXiv:2602.16311v1, §2, p. 5 (PDF 6)): points `x₀, …, x_k ∈ X`
that are affinely independent (`x₁ − x₀, …, x_k − x₀` linearly independent) and inclusion-wise
maximal with this property: adding any further point `y ∈ X` destroys affine independence.

**Formalization Note** The basis is the indexed family `xs : Fin (k + 1) → (E → ℝ)`; Mathlib's
`AffineIndependent ℝ xs` is equivalent to linear independence of `xᵢ − x₀`, `i ∈ [k]`.
Maximality is stated for every `y ∈ X` outside `{x₀, …, x_k}`: the family `y, x₀, …, x_k` is not
affinely independent. -/
def IsAffineBasisOf {E : Type} (X : Set (E → ℝ)) {k : ℕ} (xs : Fin (k + 1) → E → ℝ) : Prop :=
  (∀ i, xs i ∈ X) ∧ AffineIndependent ℝ xs ∧
    ∀ y ∈ X, y ∉ Set.range xs →
      ¬ AffineIndependent ℝ (Fin.cons y xs : Fin (k + 2) → E → ℝ)

/-- **The matroid `A_X`** (arXiv:2602.16311v1, §3.1, p. 6 (PDF 7)): for an affine basis
`{x₀, …, x_k}` of `X` and `F ⊆ E`, `A(F) := {xᵢ − x₀ : i ∈ [k]} ∪ {χ_e : e ∈ F}` and
`F ∈ A_X` iff `A(F)` is linearly independent.

**Formalization Note** `A(F)` is read as the indexed family (`Sum.elim`) of the `k` difference
vectors and the `|F|` unit vectors `χ_e = Pi.single e 1`, so a coincidence of some `xᵢ − x₀` with
some `χ_e` counts as a linear dependence (as it must for `A_X` to be a matroid of rank
`|E| − k`). -/
def InAX {E : Type} [DecidableEq E] {k : ℕ} (xs : Fin (k + 1) → E → ℝ) (F : Finset E) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun i : Fin k => xs i.succ - xs 0) (fun e : F => (Pi.single (e : E) (1 : ℝ) : E → ℝ)))

end IdentifyControl


