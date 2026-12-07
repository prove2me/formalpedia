-- Prove2me | Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM
-- name    : IntersubjGPT_EVM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:55.788294+00:00
-- url     : https://prove2.me/theorems/2357dd65-f082-5195-bd2d-43a628d300d2
-- title:
--   Effect-valued measures, their joint measurements and coarse-grainings, Definition S.1, coin-tossing EVMs
-- statement:
--   Let $(X,\Sigma_X)$ be a measurable space. An **effect-valued measure (EVM)** on $X$ is a map $A:\Sigma_X\to E_S$ with $A(X)=1_S$ and
--   $$A\Big(\bigcup_{n}U_n\Big)(s)=\sum_n A(U_n)(s)$$
--   for every countable family of pairwise disjoint measurable sets and every state $s$; $M_S(X)$ is the set of EVMs.
--
--   1. $C\in M_S(X\times Y)$ (product $\sigma$-algebra) is a **joint measurement** of $A\in M_S(X)$ and $B\in M_S(Y)$ if $C(U\times Y)=A(U)$ and $C(X\times V)=B(V)$ for all measurable $U$, $V$.
--   2. $B\in M_S(Y)$ is a **coarse-graining** of $A$ if $B(V)=A(\pi^{-1}(V))$ for some measurable $\pi:X\to Y$.
--   3. **Definition S.1.** $A$ is **intersubjective** if every $B\in\mathrm{JM}(A,A)$ is the canonical joint measurement: $B(U_1\times U_2)=A(U_1\cap U_2)$ for all measurable $U_1,U_2$; it is **completely intersubjective** if every coarse-graining of $A$ is intersubjective.
--   4. The **coin-tossing** EVM of a probability measure $\mu$ on $Y$ is $B(V)=\mu(V)1_S$.
--
--   The definitions are written over an effect space together with an evaluation $\mathrm{ev}(s,a)\in\mathbb R$ of an effect at a state: $a(s)$ for a GPT, $\mathrm{Re}\langle\psi,a\psi\rangle$ for quantum theory (vector states $\psi$), where statewise $\sigma$-additivity is weak $\sigma$-additivity of a POVM.
--
--   **Formalization Note** An EVM is a map from subsets of $X$ to effects that is an effect on every measurable set, equals $1_S$ on $X$, is $\sigma$-additive at every state, and is $0$ on non-measurable sets; this last convention only makes equality of EVMs (uniqueness of joint measurements, extreme points) refer to $\Sigma_X$.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Appendix S4 p. 14 (EVM, (S4.1)-(S4.4), Definition S.1), coin-tossing measurement p. 16

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

/-!
Continuous-outcome measurements (Umekawa, Ono, Arai, arXiv:2603.01575v2, Appendix S4,
pp. 14-16): effect-valued measures (EVMs) on a measurable space, joint measurements on the
product σ-algebra, measurable coarse-grainings, Definition S.1 (intersubjectivity as uniqueness
of the self-joint measurement), complete intersubjectivity, and coin-tossing EVMs (Lemma S.10).

The definitions are written over the abstract effect space of
`Definitions.Def_IntersubjGPT_Measurements` together with a family `ev : St → V → ℝ` of
"evaluations at a state", used for the statewise σ-additivity (S4.1):
* GPT: `St = S`, `ev s a = a(s)` (`gptEval`);
* quantum: `St = H`, `ev ψ a = Re⟨ψ, a ψ⟩` (`qEval`); σ-additivity on all vector states is the
  weak σ-additivity of a POVM.

An EVM is defined on the σ-algebra `Σ_X`; as a function on all subsets it is extended by `0` on
non-measurable sets, so that two EVMs are equal exactly when they agree on `Σ_X`, and convex
combinations, extreme points and uniqueness of joint measurements refer to `Σ_X` only.
-/

namespace IntersubjGPT

open MeasureTheory

section EVM

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [PartialOrder V]

/-- An **EVM** `A : Σ_X → E_S` (p. 14): `A(U)` is an effect for every measurable `U`,
`A(X) = 1_S`, and `A(⋃ U_n)(s) = Σ_n A(U_n)(s)` for every countable family of pairwise disjoint
measurable sets and every state `s` (S4.1). Values on non-measurable sets are `0` (convention). -/
def IsEVM (Eff : Set V) (u : V) {St : Type*} (ev : St → V → ℝ) {X : Type*} [MeasurableSpace X]
    (A : Set X → V) : Prop :=
  (∀ U, MeasurableSet U → A U ∈ Eff) ∧ (∀ U, ¬ MeasurableSet U → A U = 0) ∧
    A Set.univ = u ∧
    ∀ U : ℕ → Set X, (∀ n, MeasurableSet (U n)) → Pairwise (Function.onFun Disjoint U) →
      ∀ s, HasSum (fun n => ev s (A (U n))) (ev s (A (⋃ n, U n)))

/-- `M_S(X)` for a measurable space `X` (p. 14): the set of all EVMs on `X`. -/
def EVMs (Eff : Set V) (u : V) {St : Type*} (ev : St → V → ℝ) (X : Type*) [MeasurableSpace X] :
    Set (Set X → V) :=
  {A | IsEVM Eff u ev A}

/-- `JM(A, B)` for EVMs (S4.2, p. 14): the EVMs `C` on `X × Y` (product σ-algebra) with
`C(U × Y) = A(U)` and `C(X × V) = B(V)` for all measurable `U`, `V`. -/
def JMevm (Eff : Set V) (u : V) {St : Type*} (ev : St → V → ℝ) {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (A : Set X → V) (B : Set Y → V) : Set (Set (X × Y) → V) :=
  {C | IsEVM Eff u ev C ∧ (∀ U, MeasurableSet U → C (U ×ˢ Set.univ) = A U) ∧
    ∀ W, MeasurableSet W → C (Set.univ ×ˢ W) = B W}

/-- Coarse-graining of EVMs (S4.3, p. 14): `B(V) = A(π⁻¹(V))` for all measurable `V`, for some
measurable `π : X → Y`. -/
def IsCoarseGrainingEVM {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (A : Set X → V)
    (B : Set Y → V) : Prop :=
  ∃ π : X → Y, Measurable π ∧ ∀ W, MeasurableSet W → A (π ⁻¹' W) = B W

/-- Definition S.1 (p. 14): `A` is **intersubjective** if every `B ∈ JM(A, A)` coincides with
the canonical joint measurement, `B(U₁ × U₂) = A(U₁ ∩ U₂)` for all measurable `U₁, U₂` (S4.4). -/
def IsIntersubjectiveEVM (Eff : Set V) (u : V) {St : Type*} (ev : St → V → ℝ) {X : Type*}
    [MeasurableSpace X] (A : Set X → V) : Prop :=
  ∀ B ∈ JMevm Eff u ev A A, ∀ U₁ U₂, MeasurableSet U₁ → MeasurableSet U₂ →
    B (U₁ ×ˢ U₂) = A (U₁ ∩ U₂)

/-- Definition S.1 (p. 14): `A` is **completely intersubjective** if every coarse-graining of
`A` (an EVM `B` on any measurable space `Y`) is intersubjective. -/
def IsCompletelyIntersubjectiveEVM.{w} (Eff : Set V) (u : V) {St : Type*} (ev : St → V → ℝ)
    {X : Type w} [MeasurableSpace X] (A : Set X → V) : Prop :=
  ∀ (Y : Type w) [MeasurableSpace Y] (B : Set Y → V), B ∈ EVMs Eff u ev Y →
    IsCoarseGrainingEVM A B → IsIntersubjectiveEVM Eff u ev B

open Classical in
/-- The **coin-tossing** EVM `B(V) = μ(V) 1_S` of a probability measure `μ` on `Y` (p. 16). -/
noncomputable def coinEVM (u : V) {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) : Set Y → V :=
  fun W => if MeasurableSet W then (μ W).toReal • u else 0

end EVM

section Instances

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- GPT evaluation: `ev s a = a(s)`. -/
def gptEval (S : Set E) : S → (S → ℝ) → ℝ := fun s a => a s

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped InnerProductSpace in
/-- Quantum evaluation on vector states: `ev ψ a = Re⟨ψ, a ψ⟩`. -/
noncomputable def qEval : H → (H →L[ℂ] H) → ℝ := fun ψ a => RCLike.re ⟪ψ, a ψ⟫_ℂ

end Instances

end IntersubjGPT


