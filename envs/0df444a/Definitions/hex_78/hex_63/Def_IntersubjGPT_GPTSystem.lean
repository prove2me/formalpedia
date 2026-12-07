-- Prove2me | Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
-- name    : IntersubjGPT_GPTSystem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:23.871091+00:00
-- url     : https://prove2.me/theorems/7863a8be-4105-595b-b8f4-4e748e9a04dd
-- title:
--   GPT systems, affine effects, classical systems (simplices), discrimination, coin tossing, direct sums
-- statement:
--   A **GPT system** is a compact convex set $S$ (the **state space**) in a real topological vector space $E$. An **effect** is an affine map $a:S\to[0,1]$, i.e. $a(\theta s+(1-\theta)t)=\theta a(s)+(1-\theta)a(t)$ for $s,t\in S$, $\theta\in[0,1]$; $E_S$ is the set of effects, ordered pointwise ($a\le b$ iff $a(s)\le b(s)$ for all $s$), with least and greatest elements $0_S$ and $1_S$. The state space is **separated by effects**: for $s_1\ne s_2$ there is $a\in E_S$ with $a(s_1)\ne a(s_2)$. Pure states are the extreme points $\mathrm{ext}(S)$.
--
--   1. $S$ is **classical** if it is a simplex: $S=\mathrm{conv}\{v_1,\dots,v_n\}$ for affinely independent $v_1,\dots,v_n$.
--   2. For an ensemble $(s_x,p_x)_{x\in X}$ the **success probability** of $A\in M_S(X)$ is $\sum_x p_x a_x(s_x)$; $A$ **perfectly distinguishes** $(s_x)$ if $a_x(s_x)=1$ for all $x$.
--   3. The **coin-tossing measurement** of a probability vector $(\lambda_x)$ is $(\lambda_x 1_S)_{x\in X}$.
--   4. The **direct sum** of state spaces $S_1\subseteq E_1$, $S_2\subseteq E_2$ is $S_1\oplus S_2=\{(\lambda s_1,(1-\lambda)s_2):\lambda\in[0,1],\ s_i\in S_i\}\subseteq E_1\times E_2$, and the direct sum $A\oplus B=(c_z)_{z\in X\sqcup Y}$ of $A\in M_{S_1}(X)$, $B\in M_{S_2}(Y)$ is given by $c_z(\lambda s_1+(1-\lambda)s_2)=\lambda a_z(s_1)$ for $z\in X$ and $(1-\lambda)b_z(s_2)$ for $z\in Y$.
--
--   With $V=(S\to\mathbb R)$, $\mathcal E=E_S$ and $u=1_S$ this is the instance of the effect-space notions used by all GPT statements.
--
--   **Formalization Note** Effects are functions on the subtype $S$, so equal effects agree on every state and nothing else. No continuity of effects is assumed, as in the paper. The paper writes the direct sum informally as $\{\lambda s_1+(1-\lambda)s_2\}$; the formula for $c_z$ reads off $\lambda$, $s_1$, $s_2$ from a point, which is the direct sum of the cones used here.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, GPT framework p. 2, classical system p. 2, state discrimination p. 4, coin-tossing p. 3, direct sum (Example 5) p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements

/-!
Systems of a generalized probabilistic theory (GPT) (Umekawa, Ono, Arai, arXiv:2603.01575v2,
p. 2): a compact convex state space `S`, effects = affine maps `S → [0,1]` with the pointwise
order, separation of states by effects; classical systems (simplices, p. 2); state
discrimination and perfect distinguishability (p. 4); coin-tossing measurements (p. 3); the
direct sum of state spaces and of measurements (Example 5, p. 8).

Effects are functions on the state space itself (`S → ℝ`, `S` coerced to a type), so two
effects are equal exactly when they agree on every state. The GPT instance of the abstract
effect space of `Definitions.Def_IntersubjGPT_Measurements` is
`V = S → ℝ`, `Eff = effects S`, `u = 1` (the constant `1_S`); its order is the pointwise order
`a ≤ b :⇔ ∀ s ∈ S, a(s) ≤ b(s)` of p. 2.
-/

namespace IntersubjGPT

open Finset

section GPT

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `f : S → ℝ` is **affine** on `S`: it preserves convex combinations of states,
`f(θ s + (1 - θ) t) = θ f(s) + (1 - θ) f(t)` for `s, t ∈ S`, `θ ∈ [0,1]` (whenever the
combination is a state). No continuity is required (p. 2). -/
def IsAffineOn (S : Set E) (f : S → ℝ) : Prop :=
  ∀ (s t r : S) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → (r : E) = θ • (s : E) + (1 - θ) • (t : E) →
    f r = θ * f s + (1 - θ) * f t

/-- `E_S` (p. 2): the **effects**, i.e. the affine maps `a : S → [0,1]`. -/
def effects (S : Set E) : Set (S → ℝ) :=
  {a | IsAffineOn S a ∧ 0 ≤ a ∧ a ≤ 1}

/-- A GPT **system** (p. 2): a compact convex state space `S` in a real topological vector space
`E`, separated by effects: for `s₁ ≠ s₂ ∈ S` there is an effect `a` with `a(s₁) ≠ a(s₂)`. -/
structure GPTSystem (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] where
  /-- the state space -/
  S : Set E
  /-- `S` is compact -/
  isCompact : IsCompact S
  /-- `S` is convex -/
  convex : Convex ℝ S
  /-- the state space is separated by effects -/
  separated : ∀ s₁ s₂ : S, s₁ ≠ s₂ → ∃ a ∈ effects S, a s₁ ≠ a s₂

/-- A **classical** system (p. 2): the state space is a simplex, the convex hull of finitely many
affinely independent points. -/
def IsClassical (S : Set E) : Prop :=
  ∃ (n : ℕ) (v : Fin n → E), AffineIndependent ℝ v ∧ S = convexHull ℝ (Set.range v)

/-- The success probability `Σ_x p_x a_x(s_x)` of the measurement `A = (a_x)` in discriminating
the ensemble `(s_x, p_x)_{x ∈ X}` (p. 4). -/
def successProb {S : Set E} {X : Type*} [Fintype X] (A : X → S → ℝ) (s : X → S) (p : X → ℝ) :
    ℝ :=
  ∑ x, p x * A x (s x)

/-- The family of states `(s_x)` is **perfectly distinguished** by `A = (a_x)` if `a_x(s_x) = 1`
for every `x` (p. 4). -/
def PerfectlyDistinguishes {S : Set E} {X : Type*} (A : X → S → ℝ) (s : X → S) : Prop :=
  ∀ x, A x (s x) = 1

/-- The **coin-tossing measurement** `(λ_x 1_S)_{x ∈ X}` (p. 3). -/
def coinToss (S : Set E) {X : Type*} (lam : X → ℝ) : X → S → ℝ :=
  fun x => lam x • (1 : S → ℝ)

end GPT

section DirectSum

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- The **direct sum** of state spaces (Example 5, p. 8), written informally there as
`S₁ ⊕ S₂ = {λ s₁ + (1 - λ) s₂}`; here as the standard direct sum of the cones,
`{(λ s₁, (1 - λ) s₂) | λ ∈ [0,1], s₁ ∈ S₁, s₂ ∈ S₂} ⊆ E₁ × E₂`. -/
def directSumState (S₁ : Set E₁) (S₂ : Set E₂) : Set (E₁ × E₂) :=
  {p | ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p = (l • s₁, (1 - l) • s₂)}

/-- `C = (c_z)_{z ∈ X ⊔ Y}` is the **direct sum** `A ⊕ B` of `A ∈ M_{S₁}(X)` and `B ∈ M_{S₂}(Y)`
(Example 5, p. 8): `c_z(λ s₁ + (1 - λ) s₂) = λ a_z(s₁)` for `z ∈ X` and `(1 - λ) b_z(s₂)` for
`z ∈ Y`. -/
def IsDirectSumMeasurement {S₁ : Set E₁} {S₂ : Set E₂} {X Y : Type*} (A : X → S₁ → ℝ)
    (B : Y → S₂ → ℝ) (C : X ⊕ Y → directSumState S₁ S₂ → ℝ) : Prop :=
  ∀ (l : ℝ) (s₁ : S₁) (s₂ : S₂)
    (h : ((l • (s₁ : E₁), (1 - l) • (s₂ : E₂)) : E₁ × E₂) ∈ directSumState S₁ S₂),
    0 ≤ l → l ≤ 1 →
      (∀ x, C (Sum.inl x) ⟨_, h⟩ = l * A x s₁) ∧ (∀ y, C (Sum.inr y) ⟨_, h⟩ = (1 - l) * B y s₂)

end DirectSum

end IntersubjGPT


