-- Prove2me | Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
-- name    : ApproxDegradable_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:23.738941+00:00
-- url     : https://prove2.me/theorems/fde2bdd2-794c-5d7b-af0c-4c3fc6cebc32
-- title:
--   Complementary channel $\Phi^c$, composition $\Xi\circ\Phi$, Stinespring state $V\sigma V^\dagger$ and $\Phi\otimes\mathrm{id}$
-- statement:
--   Channels are finite Kraus families $\{K_k\}_{k\in\iota}$, $K_k:A\to B$, $\sum_kK_k^\dagger K_k=1_A$ (the published `WildeQIT.QChannel`). Such a family is the same datum as the Stinespring isometry $V=\sum_kK_k\otimes|k\rangle_E:A\to B\otimes E$ with environment $E$ indexed by $\iota$ (p. 2); $|E|=|\iota|$.
--
--   - **Complementary channel** $\Phi^c(\rho)=\operatorname{tr}_B V\rho V^\dagger$, a channel $A\to E$ with Kraus operators $(L_j)_{k,x}=(K_k)_{j,x}$, $j\in B$; so $\Phi^c(\rho)_{kl}=\operatorname{Tr}(K_k\rho K_l^\dagger)$.
--   - **Composition** $\Xi\circ\Phi$ of $\Phi:A\to B$ and $\Xi:B\to C$, Kraus operators $M_jK_i$.
--   - **Stinespring state** $V\sigma V^\dagger$ on $B\otimes E$: $(V\sigma V^\dagger)_{(j,k),(j',k')}=(K_k\sigma K_{k'}^\dagger)_{jj'}$.
--   - **Channel on the first factor**: $(\Phi\otimes\mathrm{id}_R)(\rho)=\sum_k(K_k\otimes1_R)\rho(K_k\otimes1_R)^\dagger$ for $\rho$ on $A\otimes R$.
--
--   **Formalization Note** The completeness relations of $\Phi^c$ and $\Xi\circ\Phi$ are proved in the definitions. No junk values.
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Section 2, Quantum channels, pp. 2-3

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Sutter, Scholz, Winter, Renner, *Approximate Degradable Quantum Channels*, arXiv:1412.0980v3,
Section 2, "Quantum channels", pp. 2-3: "every quantum channel Φ : S(A) → S(B) can be written in
terms of an isometry V from A to the joint system B ⊗ E followed by a partial trace such that
Φ(ρ) = tr_E[V ρ V†] … Tracing out system B instead of E defines a complementary channel
Φc(ρ) = tr_B[V ρ V†] … suppose the environment has dimension |E| := dim E."

Channels are the published Kraus families `WildeQIT.QChannel a b` (finite index types, complex
matrices). A Kraus family `{K_k}_{k ∈ ι}` is the same datum as a Stinespring isometry
`V = ∑_k K_k ⊗ |k⟩_E : A → B ⊗ E` with environment `E` indexed by `ι`; every isometry
`V : A → B ⊗ E` arises this way (`K_k = (1_B ⊗ ⟨k|) V`). So quantifying over `N : QChannel a b`
quantifies over all channels together with all their Stinespring dilations, and `|E|` is
`Fintype.card N.ι`.
-/

open Matrix
open scoped Kronecker

namespace ApproxDegradable

/-- The complementary channel `Φc(ρ) = tr_B[V ρ V†]` of the Stinespring dilation
`V = ∑_k K_k ⊗ |k⟩_E` of `N` (p. 2), as a channel `A → E` (`E` indexed by `N.ι`). Its Kraus
operators are indexed by `j ∈ B`: `(L_j)_{k,x} = (K_k)_{j,x}`, so that
`Φc(ρ)_{k,l} = ∑_j (K_k ρ K_l†)_{j,j} = Tr(K_k ρ K_l†)`. -/
def complChannel {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : WildeQIT.QChannel a b) : WildeQIT.QChannel a N.ι where
  ι := b
  K := fun j => Matrix.of fun k x => N.K k j x
  complete := by
    rw [← N.complete]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]

/-- The composition `M ∘ N` of channels `N : A → B` and `M : B → C`, with Kraus operators
`M_j K_i`. -/
def compChannel {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] (M : WildeQIT.QChannel b c) (N : WildeQIT.QChannel a b) :
    WildeQIT.QChannel a c where
  ι := N.ι × M.ι
  K := fun p => M.K p.2 * N.K p.1
  complete := by
    rw [Fintype.sum_prod_type]
    have h : ∀ i, ∑ j, (M.K j * N.K i)ᴴ * (M.K j * N.K i) = (N.K i)ᴴ * N.K i := by
      intro i
      have : ∀ j, (M.K j * N.K i)ᴴ * (M.K j * N.K i) =
          (N.K i)ᴴ * ((M.K j)ᴴ * M.K j) * N.K i := by
        intro j
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Matrix.sum_mul, ← Matrix.mul_sum,
        M.complete, Matrix.mul_one]
    simp_rw [h]
    exact N.complete

/-- The joint output–environment state `V σ V†` of the Stinespring dilation
`V = ∑_k K_k ⊗ |k⟩_E` of `N`, on `B ⊗ E` (indexed by `b × N.ι`):
`(V σ V†)_{(j,k),(j',k')} = (K_k σ K_{k'}†)_{j,j'}`. Its partial traces are `N(σ)` (over `E`) and
`Φc(σ)` (over `B`). -/
def stinespringState {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : WildeQIT.QChannel a b) (σ : Matrix a a ℂ) : Matrix (b × N.ι) (b × N.ι) ℂ :=
  Matrix.of fun p q => (N.K p.2 * σ * (N.K q.2)ᴴ) p.1 q.1

/-- The channel `N` applied to the first tensor factor of a state on `A ⊗ R`:
`(N ⊗ id_R)(ρ) = ∑_k (K_k ⊗ 1_R) ρ (K_k ⊗ 1_R)†` (the paper's `Φ_{Aj→Bj}(ρ_{A1…An})` with the
system `A_j` written as the first factor). -/
def applyFirst {a b r : Type} [Fintype a] [Fintype b] [Fintype r] [DecidableEq a]
    [DecidableEq r] (N : WildeQIT.QChannel a b) (ρ : Matrix (a × r) (a × r) ℂ) :
    Matrix (b × r) (b × r) ℂ :=
  ∑ k, (N.K k ⊗ₖ (1 : Matrix r r ℂ)) * ρ * (N.K k ⊗ₖ (1 : Matrix r r ℂ))ᴴ

end ApproxDegradable


