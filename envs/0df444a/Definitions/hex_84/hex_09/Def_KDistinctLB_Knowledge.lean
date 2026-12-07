-- Prove2me | Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
-- name    : KDistinctLB_Knowledge
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:45.998486+00:00
-- url     : https://prove2.me/theorems/84095673-4009-5be3-b23d-5123735b8ec9
-- title:
--   Knowledge systems, knowledge operators $\Upsilon^{\triangle}$ and the query gain operator $\Psi^\partial$
-- statement:
--   Let $M$ be the types of a hidden computational problem.
--
--   1. A **pseudo-knowledge system** assigns to each $\mu\in M$ a family $L^\triangle_\mu$ of subsets of $[n]$. A **knowledge system** $L^+$ is one in which no $L^+_\mu$ contains $\emptyset$ and every $L^+_\mu$ is upward closed (Definition 3.16).
--   2. $L^-_\mu=2^{[n]}\setminus L^+_\mu$, and $L^{\partial i}_\mu=\{S\in L^-_\mu: S\cup\{i\}\in L^+_\mu\}$ (p. 21 and Definition 3.20).
--   3. **Knowledge operators** (Definition 3.17): $\Upsilon^\triangle_\mu|\hat\sigma\rangle=\Upsilon_\mu|\hat\sigma\rangle$ if $\operatorname{supp}\sigma\in L^\triangle_\mu$ and $0$ otherwise, and
--   $$\Upsilon^\triangle=\bigoplus_{\mu\in M}\sqrt{p_\mu}\,\Upsilon^\triangle_\mu:\mathcal X\to\mathcal Y.$$
--   4. **Query gain operator** (Definition 3.20): $\Psi^\partial:\mathcal X\otimes\mathcal I\to\mathcal Y\otimes\mathcal I$, $|\phi\rangle|i\rangle\mapsto(\Upsilon^{\partial i}\phi)|i\rangle$, extended by the identity on $\mathcal C\otimes\mathcal W$.
--
--   The quantity $\|\Upsilon^+\psi_t\|$ is the algorithm's knowledge; $\Psi^\partial$ measures how much knowledge one query can add.
--
--   **Formalization Note** $\Upsilon^\triangle_\mu$ is written as $\Upsilon_\mu$ composed with the orthogonal projector $\sum_{\sigma:\operatorname{supp}\sigma\in L^\triangle_\mu}|\hat\sigma\rangle\langle\hat\sigma|$, which is (3.40) because the Fourier basis is orthonormal.
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, pp. 20–23, Definitions 3.16, 3.17 (Eqs. (3.40)–(3.41)), 3.20

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

/-!
# Knowledge systems, knowledge operators and the query gain operator
(Belovs, Sections 3.7 and 3.9)

A. Belovs, *Tight Quantum Lower Bound for k-Distinctness*, arXiv:2604.05133v2,
Definition 3.16 (p. 20), Definition 3.17 (p. 21, Eqs. (3.40)–(3.41)), `L⁻` (p. 21),
Definition 3.20 (p. 23).
-/

noncomputable section

open Classical

namespace KDistinctLB

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

/-- A knowledge system `L⁺` on the types `M` (Definition 3.16): a pseudo-knowledge system
`μ ↦ L⁺_μ ⊆ 2^{[n]}` such that no `L⁺_μ` contains `∅` and every `L⁺_μ` is upward closed.
(A pseudo-knowledge system is any map `M → Set (Finset (Fin n))`.) -/
def IsKnowledgeSystem (L : M → Set (Finset (Fin n))) : Prop :=
  ∀ μ, ∅ ∉ L μ ∧ ∀ S S' : Finset (Fin n), S ⊆ S' → S ∈ L μ → S' ∈ L μ

/-- `L⁻_μ = 2^{[n]} \ L⁺_μ` (p. 21). -/
def Lminus (L : M → Set (Finset (Fin n))) : M → Set (Finset (Fin n)) :=
  fun μ => (L μ)ᶜ

/-- `L^{∂i}_μ = {S ∈ L⁻_μ : S ∪ {i} ∈ L⁺_μ}` (Definition 3.20). -/
def Ldel (L : M → Set (Finset (Fin n))) (i : Fin n) : M → Set (Finset (Fin n)) :=
  fun μ => {S | S ∉ L μ ∧ insert i S ∈ L μ}

/-- The orthogonal projector of `X` onto `span{|σ̂⟩ : supp(σ) ∈ 𝓛}`, i.e.
`Σ_{σ : supp σ ∈ 𝓛} |σ̂⟩⟨σ̂|` (the Fourier basis is orthonormal). -/
def fourierProj (𝓛 : Set (Finset (Fin n))) : Matrix (Inp n q) (Inp n q) ℂ :=
  fun x x' => ∑ σ : Inp n q,
    if supp σ ∈ 𝓛 then fourier σ x * star (fourier σ x') else 0

namespace HiddenProblem

variable (P : HiddenProblem n q M I R)

/-- The (pseudo-)knowledge operator of type `μ` (Eq. (3.40)):
`Υ^△_μ |σ̂⟩ = Υ_μ |σ̂⟩` if `supp(σ) ∈ L^△_μ`, and `0` otherwise. -/
def knowOpT (L : M → Set (Finset (Fin n))) (μ : M) : Matrix I (Inp n q) ℂ :=
  P.UpsT μ * fourierProj (L μ)

/-- The (pseudo-)knowledge operator `Υ^△ = ⊕_μ √p_μ Υ^△_μ : X → Y` (Eq. (3.41)). -/
def knowOp (L : M → Set (Finset (Fin n))) : Matrix I (Inp n q) ℂ :=
  ∑ μ, ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) • P.knowOpT L μ

/-- The query gain operator `Ψ^∂ : X ⊗ A → Y ⊗ A`, `|ϕ⟩_X |i⟩_I ↦ (Υ^{∂i} ϕ)_Y |i⟩_I`
(Definition 3.20), identity on `C ⊗ W`; `Υ^{∂i}` is the pseudo-knowledge operator of
`L^{∂i}`. -/
def psiDel (L : M → Set (Finset (Fin n))) :
    Matrix (I × Reg n q W) (Inp n q × Reg n q W) ℂ :=
  fun p p' => if p.2 = p'.2 then P.knowOp (Ldel L p.2.1.1) p.1 p'.1 else 0

end HiddenProblem

end KDistinctLB


