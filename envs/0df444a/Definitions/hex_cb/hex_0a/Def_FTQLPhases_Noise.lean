-- Prove2me | Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
-- name    : FTQLPhases_Noise
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:50.146918+00:00
-- url     : https://prove2.me/theorems/cb0aa26d-e488-58ed-a8ea-3219be83f4c8
-- title:
--   General channel noise with its decomposition, $\lambda$-bounded distributions and $L_\lambda$ (Definition 4), parametrized classes (Definition 5)
-- statement:
--   General channel noise $N=\sum_\alpha \mathrm{pr}(\alpha)\Phi_\alpha$ (Eq. (15)) is recorded with its decomposition and a Kraus representation of each $\Phi_\alpha$ (Eq. (E5)); $N\circ M$ carries the product decomposition (Eqs. (B13), (E22)).
--
--   **Definition 4.** A weighted family with support map $g$ is $\lambda$-bounded if $\sum_{\alpha:A\subseteq g(\alpha)}\mathrm{pr}(\alpha)\le\lambda^{|A|}$ for all $A$; the class $L_\lambda$ of local stochastic noise is the set of channels admitting a decomposition whose support distribution $\mathrm{pr}(A)=\sum_{\operatorname{supp}\Phi_\alpha=A}\mathrm{pr}(\alpha)$ (Eq. (17)) is $\lambda$-bounded. Measurement-error distributions in $M_\zeta$ are probability distributions on outcome errors with $\zeta$-bounded support distribution (Eq. (21)).
--
--   **Definition 5.** A parametrized class $N_\tau$ (a set of channels on each system) satisfies, for $\tau\in(0,1)$: (1) $N_\kappa\subseteq N_\tau$ for $\kappa\le\tau$; (2) some $L_\lambda\subseteq N_\tau$, $\lambda>0$; (3) $N_{\tau_1}\circ N_{\tau_2}\subseteq N_{\tau_1+\tau_2}$.
--
--   **Formalization Note** Decompositions are finite (terms of equal support can be merged). $L_\lambda$ is defined by the same inequality for every real $\lambda$. Property 1 is read for $0\le\kappa\le\tau$ (strengths lie in $[0,1)$, p. 6, and the proof of Proposition 2 uses $0\le\kappa\le\tau$). Property 3 is read for $\tau_1,\tau_2>0$ with $\tau_1+\tau_2<1$, where $N_{\tau_1+\tau_2}$ is a class of Definition 5.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Eq. (15), p. 6; Definition 4, pp. 6-7; Eq. (17); Definition 5, p. 7; Eq. (21), p. 8

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic

/-!
# General channel noise, λ-bounded distributions, local stochastic noise, parametrized classes

Coane, Gu, Kubica, arXiv:2609.39879v1, Eq. (15) (p. 6), Definition 4 (pp. 6-7), Eq. (17),
Definition 5 (p. 7), Eq. (21) (p. 8), Eqs. (E4)-(E5) (p. 33).

**Formalization Note.**
* General channel noise `N = Σ_α pr(α) Φ_α` (Eq. (15)) is recorded with its decomposition as data
  (`KDecomp`): a finite family of weights and, for each `α`, a Kraus representation of `Φ_α`
  (Eq. (E5)). Finite families lose nothing: terms with equal support can be merged into one channel
  of that support.
* Definition 4: the distribution `pr(A) = Σ_{supp Φ_α = A} pr(α)` over subsets is `λ`-bounded when
  `Σ_{A' ⊇ A} pr(A') = Σ_{α : A ⊆ supp Φ_α} pr(α) ≤ λ^{|A|}` for all `A` (`IsBoundedDist`).
  `LocStoch λ` (the class `L_λ`) is the set of channels admitting a decomposition with
  `λ`-bounded support distribution; it is defined by the same inequality for every real `λ`
  (Definition 4 uses it for `λ ∈ [0, 1)`).
* Noise classes are families `𝒩 τ k` of sets of channels on the `k`-th system.
  Definition 5 (`IsParametrizedClass`) is imposed for `τ ∈ (0, 1)`, as printed; property 1
  ("for all `κ ≤ τ`") is read for `κ ∈ [0, τ]`, since noise strengths range over `[0, 1)` (p. 6);
  property 3 is read for `τ₁, τ₂ > 0` with `τ₁ + τ₂ < 1`, the range in which `𝒩_{τ₁+τ₂}` is a
  class of Definition 5.
-/

open Matrix

namespace FTQLPhases

/-- General channel noise with its decomposition (Eq. (15)) and a Kraus representation of each
term (Eq. (E5)): `N(ρ) = Σ_α pr(α) Σ_j K_{α,j} ρ K_{α,j}†`. -/
structure KDecomp (V : Type) (d : ℕ) : Type 1 where
  /-- index set of the decomposition -/
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  /-- the probabilities `pr(α)` -/
  pr : ι → ℝ
  /-- Kraus index set of `Φ_α` -/
  κ : ι → Type
  [fκ : ∀ i, Fintype (κ i)]
  [dκ : ∀ i, DecidableEq (κ i)]
  /-- Kraus operators of `Φ_α` -/
  K : (i : ι) → κ i → Op V d

attribute [instance] KDecomp.fι KDecomp.dι KDecomp.fκ KDecomp.dκ

namespace KDecomp

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- The channel `Φ_α`. -/
noncomputable def chan (D : KDecomp V d) (i : D.ι) : SupOp (Cfg V d) (Cfg V d) :=
  fun X => ∑ j, D.K i j * X * (D.K i j)ᴴ

/-- The channel `N = Σ_α pr(α) Φ_α`. -/
noncomputable def apply (D : KDecomp V d) : SupOp (Cfg V d) (Cfg V d) :=
  fun X => ∑ i, (D.pr i : ℂ) • D.chan i X

/-- `pr` is a probability distribution and each `Φ_α` is trace preserving. -/
def IsValid (D : KDecomp V d) : Prop :=
  (∀ i, 0 ≤ D.pr i) ∧ ∑ i, D.pr i = 1 ∧ ∀ i, ∑ j, (D.K i j)ᴴ * D.K i j = 1

/-- `D` is a decomposition of the channel `N`. -/
def Represents (D : KDecomp V d) (N : SupOp (Cfg V d) (Cfg V d)) : Prop :=
  D.IsValid ∧ ∀ X, D.apply X = N X

/-- The product decomposition of `N ∘ M` (Eqs. (B13), (E22)):
`Σ_{α,β} pr_N(α) pr_M(β) Φ_α ∘ Φ_β` with Kraus operators `K_α J_β`. -/
def comp (N M : KDecomp V d) : KDecomp V d where
  ι := N.ι × M.ι
  pr := fun p => N.pr p.1 * M.pr p.2
  κ := fun p => N.κ p.1 × M.κ p.2
  K := fun p q => N.K p.1 q.1 * M.K p.2 q.2

end KDecomp

/-- Definition 4: a weighted family `pr` with support map `g` is `λ`-bounded:
`Σ_{α : A ⊆ g α} pr(α) ≤ λ^{|A|}` for every finite set `A`. -/
def IsBoundedDist {ι B : Type} [Fintype ι] [DecidableEq B] (pr : ι → ℝ) (g : ι → Finset B) (lam : ℝ) : Prop :=
  ∀ A : Finset B, (∑ i, if A ⊆ g i then pr i else 0) ≤ lam ^ A.card

/-- The class `L_λ` of local stochastic noise (Definition 4, Eq. (17)). -/
def LocStoch {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (lam : ℝ) :
    Set (SupOp (Cfg V d) (Cfg V d)) :=
  {N | ∃ D : KDecomp V d, D.Represents N ∧ IsBoundedDist D.pr (fun i => chanSupp (D.chan i)) lam}

/-- Measurement-error distributions of `M_ζ` (Eq. (21)): a probability distribution `pr` on
outcome errors whose support distribution (for the support map `supp`) is `ζ`-bounded. -/
def IsMeasNoise {O L : Type} [Fintype O] [DecidableEq L] (pr : O → ℝ) (supp : O → Finset L) (ζ : ℝ) : Prop :=
  (∀ μ, 0 ≤ pr μ) ∧ ∑ μ, pr μ = 1 ∧ IsBoundedDist pr supp ζ

section Classes

variable {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d]

/-- Definition 5: a parametrized class of noise `𝒩_τ` (a set of channels on each system of the
family), with properties 1-3 for `τ ∈ (0, 1)` (property 1 for `0 ≤ κ ≤ τ`). -/
def IsParametrizedClass (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d))) : Prop :=
  (∀ τ k, ∀ N ∈ 𝒩 τ k, IsChannel N) ∧
  (∀ κ τ : ℝ, 0 ≤ κ → κ ≤ τ → τ < 1 → ∀ k, 𝒩 κ k ⊆ 𝒩 τ k) ∧
  (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ lam : ℝ, 0 < lam ∧ ∀ k, LocStoch lam ⊆ 𝒩 τ k) ∧
  (∀ τ₁ τ₂ : ℝ, 0 < τ₁ → 0 < τ₂ → τ₁ + τ₂ < 1 → ∀ k,
      ∀ N₁ ∈ 𝒩 τ₁ k, ∀ N₂ ∈ 𝒩 τ₂ k, N₁ ∘ N₂ ∈ 𝒩 (τ₁ + τ₂) k)

end Classes

end FTQLPhases


