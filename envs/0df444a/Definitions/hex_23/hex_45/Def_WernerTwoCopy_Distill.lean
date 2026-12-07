-- Prove2me | Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
-- name    : WernerTwoCopy_Distill
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:56.689261+00:00
-- url     : https://prove2.me/theorems/23459b9f-9a8a-5a04-a758-a4ddd3bdd3ab
-- title:
--   Partial transpose $\varrho^{T_B}$ and $n$-copy (two-copy, one-copy) distillability
-- statement:
--   For $\varrho$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ the **partial transpose** on the second factor is $(\varrho^{T_B})_{(a,b),(c,d)}=\varrho_{(a,d),(c,b)}$. A bipartite state $\varrho$ is **two-copy distillable** if some vector $\psi\in(A_1\otimes B_1)\otimes(A_2\otimes B_2)$ of Schmidt rank at most two across $A_1A_2:B_1B_2$ satisfies
--
--   $$
--   \langle\psi|(\varrho^{T_B})^{\otimes2}|\psi\rangle<0 ,
--   $$
--
--   where $T_B$ acts on the second subsystem of each copy; it is two-copy undistillable otherwise. The same definition with $n$ copies gives **$n$-copy distillability**; $n=1$ is one-copy distillability.
--
--   **Formalization Note** The $n$ copies are indexed by $n$-tuples of pairs $(a_k,b_k)$, so $(\varrho^{T_B})^{\otimes n}$ has entries $\prod_k\varrho^{T_B}_{i_kj_k}$. The Schmidt rank of $\psi$ across $A_1\cdots A_n:B_1\cdots B_n$ is the rank of the regrouped coefficient matrix $M_{(a_1,\dots,a_n),(b_1,\dots,b_n)}=\psi((a_1,b_1),\dots,(a_n,b_n))$. The expectation is real whenever $\varrho$ is Hermitian (every state); its real part is compared with $0$. Two-copy and one-copy distillability are the cases $n=2$ and $n=1$.
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Section 1.2, p. 1

import Mathlib

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-!
# Partial transpose and copy distillability

arXiv:2607.24309v1, Section 1.2, p. 1. A bipartite `ϱ` is two-copy distillable if some vector `ψ` of
Schmidt rank at most two across `A₁A₂ : B₁B₂` satisfies `⟨ψ|(ϱ^{T_B})^{⊗2}|ψ⟩ < 0`, where `T_B` is
partial transposition on the second subsystem of each copy; two-copy undistillable otherwise.

**Formalization Note.** The definition is stated for `n` copies; two-copy distillability is `n = 2`
and one-copy distillability is `n = 1`. The `n` copies of `A × B` are indexed by `Fin n → A × B`
(copy `k` carries `(a_k, b_k)`), so `(ϱ^{T_B})^{⊗n}` has entries `∏_k ϱ^{T_B}_{i_k j_k}`. The Schmidt
rank across `A₁⋯Aₙ : B₁⋯Bₙ` is the rank of the regrouped coefficient matrix
`M_{(a_k)_k,(b_k)_k} = ψ((a_k, b_k)_k)`. The expectation is real for Hermitian `ϱ` (every state);
its real part is compared with `0`.
-/

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Partial transpose on the second factor, `(ϱ^{T_B})_{(a,b),(c,d)} = ϱ_{(a,d),(c,b)}`. -/
def partialTransposeB (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- The `n`-fold tensor power `M^{⊗n}`, indexed by `n`-tuples: entries `∏_k M_{i_k, j_k}`. -/
def kronPow {ι : Type*} (M : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun i j => ∏ k, M (i k) (j k)

/-- The coefficient matrix of `ψ ∈ (A₁B₁) ⊗ ⋯ ⊗ (AₙBₙ)` regrouped across `A₁⋯Aₙ : B₁⋯Bₙ`:
`M_{(a_k)_k, (b_k)_k} = ψ((a_k, b_k)_k)`. Its rank is the Schmidt rank of `ψ` across that cut. -/
def coeffMatrix {n : ℕ} (ψ : (Fin n → A × B) → ℂ) : Matrix (Fin n → A) (Fin n → B) ℂ :=
  fun a b => ψ (fun k => (a k, b k))

/-- `ϱ` is `n`-copy distillable: some `ψ` of Schmidt rank at most two across `A₁⋯Aₙ : B₁⋯Bₙ`
satisfies `⟨ψ|(ϱ^{T_B})^{⊗n}|ψ⟩ < 0` (Section 1.2). -/
def NCopyDistillable (ρ : Matrix (A × B) (A × B) ℂ) (n : ℕ) : Prop :=
  ∃ ψ : (Fin n → A × B) → ℂ, (coeffMatrix ψ).rank ≤ 2 ∧
    (star ψ ⬝ᵥ (kronPow (partialTransposeB ρ) n *ᵥ ψ)).re < 0

/-- Two-copy distillability (Section 1.2): the case `n = 2`. -/
def TwoCopyDistillable (ρ : Matrix (A × B) (A × B) ℂ) : Prop := NCopyDistillable ρ 2

/-- One-copy distillability: the case `n = 1` of the Section 1.2 definition. -/
def OneCopyDistillable (ρ : Matrix (A × B) (A × B) ℂ) : Prop := NCopyDistillable ρ 1

end WernerTwoCopy


