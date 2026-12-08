-- Prove2me | Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels
-- name    : PrivAmpRenyi_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:52.321562+00:00
-- url     : https://prove2.me/theorems/56b31363-12cf-5cbc-a721-6aae5e3c1d93
-- title:
--   Superoperators $N\otimes\mathrm{id}_E$, complete positivity, channels, hash channels $\mathcal R^h$ and the randomizing channel $\mathcal U$
-- statement:
--   A **superoperator** $N:\mathrm L(A)\to\mathrm L(C)$ is a complex-linear map on matrices. On a bipartite operator $X_{AE}=\sum_{e,e'}X_{ee'}\otimes|e\rangle\langle e'|$ it acts as $N\otimes\mathrm{id}_E$: $(N\otimes\mathrm{id}_E)(X)=\sum_{e,e'}N(X_{ee'})\otimes|e\rangle\langle e'|$; the paper writes $N(X_{AE})$.
--
--   * $N$ is **completely positive** if $N\otimes\mathrm{id}_k$ maps positive semidefinite operators on $A\otimes\mathbb C^k$ to positive semidefinite operators for every $k\in\mathbb N$; **trace non-increasing** if $\operatorname{Tr}N(X)\le\operatorname{Tr}X$ for every $X\ge0$; **trace preserving** if $\operatorname{Tr}N(X)=\operatorname{Tr}X$ for every $X$. A **channel** is completely positive and trace preserving (CPTP).
--   * For a function $h:\mathcal A\to\mathcal C$ between the index sets of the classical systems $A$ and $C$, the **hash channel** is $\mathcal R^h_{A\to C}(\theta_A)=\sum_{a\in\mathcal A}\langle a|\theta_A|a\rangle\,|h(a)\rangle\langle h(a)|_C$.
--   * The **perfectly randomizing channel** is $\mathcal U_{A\to C}(\theta_A)=\frac{\mathbb 1_C}{|\mathcal C|}\operatorname{Tr}[\theta]$.
--
--   **Formalization Note** Superoperators are $\mathbb C$-linear maps from $A\times A$ to $C\times C$ complex matrices. Complete positivity is stated with the ancilla $\mathbb C^k$ indexed by $\{0,\dots,k-1\}$ for every $k$, the textbook definition.
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Section 2.4, p. 6; complete positivity and trace non-increase as used in Lemma 10, p. 14

import Mathlib
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic

open Matrix
open scoped Kronecker ComplexOrder

namespace PrivAmpRenyi

/-!
# Superoperators, channels, hash channels and the perfectly randomizing channel (Section 2.4)

Dupuis, arXiv:2105.05342v2, Section 2.4, p. 6, and the notions used in Lemma 10 (p. 14).

* A superoperator `N : L(A) → L(B)` is a `ℂ`-linear map `Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ`.
* On a bipartite operator it acts as `N ⊗ id_E` (`tensorId`): with
  `X_AE = Σ_{e,e'} X_{e e'} ⊗ |e⟩⟨e'|`, `(N ⊗ id_E)(X) = Σ_{e,e'} N(X_{e e'}) ⊗ |e⟩⟨e'|`.
* Completely positive: `N ⊗ id_k` maps positive semidefinite operators on `A ⊗ ℂ^k` to positive
  semidefinite operators, for every `k`. Trace non-increasing: `Tr N(X) ≤ Tr X` for `X ≥ 0`.
  A channel is completely positive and trace preserving (CPTP).
* Hash channel of `h : 𝒜 → 𝒞`: `R^h(θ_A) = Σ_a ⟨a|θ_A|a⟩ |h(a)⟩⟨h(a)|_C`.
* Perfectly randomizing channel `U(θ_A) = (𝟙_C / |𝒞|) Tr[θ]`.
-/

/-- `(N ⊗ id_E)(X)` for a superoperator `N : L(A) → L(C)` and `X ∈ L(A ⊗ E)`: the `(e, e')` block
of the output is `N` applied to the `(e, e')` block of `X`. -/
def tensorId {A C E : Type*} (N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)
    (X : Matrix (A × E) (A × E) ℂ) : Matrix (C × E) (C × E) ℂ :=
  fun ce ce' => N (fun a a' => X (a, ce.2) (a', ce'.2)) ce.1 ce'.1

/-- Complete positivity: `N ⊗ id_k` is positive for every `k ∈ ℕ`. -/
def IsCompletelyPositive {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (A × Fin k) (A × Fin k) ℂ), X.PosSemidef → (tensorId N X).PosSemidef

/-- Trace non-increasing: `Tr N(X) ≤ Tr X` for every positive semidefinite `X`. -/
def IsTraceNonincreasing {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, X.PosSemidef → (N X).trace.re ≤ X.trace.re

/-- Trace preserving: `Tr N(X) = Tr X` for every `X`. -/
def IsTracePreserving {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, (N X).trace = X.trace

/-- A channel: a completely positive, trace-preserving map (CPTP, p. 6). -/
def IsChannel {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCompletelyPositive N ∧ IsTracePreserving N

/-- The hash channel of `h : 𝒜 → 𝒞` (p. 6): `R^h(θ) = Σ_a ⟨a|θ|a⟩ · |h(a)⟩⟨h(a)|`. -/
noncomputable def hashChannel {A C : Type*} [Fintype A] [DecidableEq C] (f : A → C) :
    Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ where
  toFun θ := ∑ a, θ a a • Matrix.single (f a) (f a) (1 : ℂ)
  map_add' θ θ' := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c θ := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- The perfectly randomizing channel `U_{A→C}(θ) = (𝟙_C / |𝒞|) · Tr[θ]` (p. 6). -/
noncomputable def unifChannel (A C : Type*) [Fintype A] [Fintype C] [DecidableEq C] :
    Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ :=
  (Matrix.traceLinearMap A ℂ ℂ).smulRight (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))

end PrivAmpRenyi


