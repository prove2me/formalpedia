-- Prove2me | Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC
-- name    : AntisymEnt_LOCC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:59.267256+00:00
-- url     : https://prove2.me/theorems/2497b55e-e991-5960-9496-413bb7c7db9b
-- title:
--   Finite-round LOCC channels between bipartite systems of any finite dimensions
-- statement:
--   LOCC maps (p. 1) are the CPTP maps "which can be implemented using a multi-round protocol where in every round, both parties carry out some local operation, followed by an exchange of classical information". A bipartite system has basis $\alpha\times\beta$ (Alice first); a map goes from operators on $\alpha\times\beta$ to operators on $\alpha'\times\beta'$.
--
--   * A **round from Alice** is $\Lambda(\rho)=\sum_{k,j,l}(A_{kj}\otimes B_{kl})\rho(A_{kj}\otimes B_{kl})^\dagger$: Alice applies the instrument $\{\mathcal E_k\}$ with Kraus operators $A_{kj}:\alpha\to\alpha'$, $\sum_{k,j}A_{kj}^\dagger A_{kj}=1$, announces $k$, and Bob applies the channel $\mathcal F_k$ with Kraus operators $B_{kl}:\beta\to\beta'$, $\sum_lB_{kl}^\dagger B_{kl}=1$.
--   * A **round from Bob** is the same with the roles exchanged.
--   * `IsLOCC` is the smallest class of maps containing all rounds and closed under composition through any finite intermediate systems.
--
--   **Formalization Note** Every CP map has a finite Kraus representation, so the rounds are all one-round protocols. A party keeps its classical record in a local register, so a later round may depend on all earlier outcomes. The completeness relations use classical decidable equality for the identity matrix; this does not affect the maps.
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Sec. I, p. 1

import Mathlib

open Matrix

namespace AntisymEnt

/-!
# Finite-round LOCC channels

Christandl, Schuch, Winter, arXiv:0910.4151v5, p. 1: LOCC maps are the CPTP maps "which can be
implemented using a multi-round protocol where in every round, both parties carry out some local
operation, followed by an exchange of classical information".

A bipartite system has basis `α × β` (Alice's index first); a map sends operators on `α × β` to
operators on `α' × β'` (any finite local bases).

* A **round from Alice** is `Λ(ρ) = Σ_k (𝓔_k ⊗ 𝓕_k)(ρ)`: Alice applies a finite instrument
  `{𝓔_k}` (CP maps with Kraus operators `A k j : α → α'`, `Σ_{k,j} A_{kj}† A_{kj} = 1`, i.e. the
  sum of the branches is trace preserving), announces `k`, and Bob applies a channel `𝓕_k`
  (Kraus operators `B k l : β → β'`, `Σ_l B_{kl}† B_{kl} = 1` for every `k`). In Kraus form,
  `Λ(ρ) = Σ_{k,j,l} (A_{kj} ⊗ B_{kl}) ρ (A_{kj} ⊗ B_{kl})†`.
* A **round from Bob** is the same with the roles exchanged.
* `IsLOCC` is the smallest class containing both kinds of rounds and closed under composition
  (with arbitrary finite intermediate systems). Local channels are one-round LOCC (one outcome);
  a party keeps its classical record in a local register, so later rounds may depend on all
  earlier outcomes.

Every CP map has a finite Kraus representation, so the rounds are exactly the paper's one-round
protocols. The identity `1` uses classical decidable equality (`open Classical`), which only
affects the proof of the completeness relation, not the maps.
-/

/-- The Kronecker product `A ⊗ B` of a map `α → α'` and a map `β → β'`. -/
def kron {α β α' β' : Type} (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) :
    Matrix (α' × β') (α × β) ℂ :=
  Matrix.kroneckerMap (· * ·) A B

open Classical in
/-- Finite-round LOCC channels from the bipartite system `α × β` to `α' × β'` (p. 1). -/
inductive IsLOCC : {α β α' β' : Type} → [Fintype α] → [Fintype β] → [Fintype α'] → [Fintype β'] →
    (Matrix (α × β) (α × β) ℂ → Matrix (α' × β') (α' × β') ℂ) → Prop
  /-- One round from Alice: a local instrument for Alice, outcome sent to Bob, a channel for Bob
  depending on the outcome. -/
  | roundA {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] {K J L : ℕ}
      (A : Fin K → Fin J → Matrix α' α ℂ) (B : Fin K → Fin L → Matrix β' β ℂ)
      (hA : ∑ k, ∑ j, (A k j)ᴴ * A k j = 1) (hB : ∀ k, ∑ l, (B k l)ᴴ * B k l = 1) :
      IsLOCC (fun (ρ : Matrix (α × β) (α × β) ℂ) =>
        ∑ k, ∑ j, ∑ l, kron (A k j) (B k l) * ρ * Matrix.conjTranspose (kron (A k j) (B k l)))
  /-- One round from Bob: a local instrument for Bob, outcome sent to Alice, a channel for Alice
  depending on the outcome. -/
  | roundB {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] {K J L : ℕ}
      (A : Fin K → Fin L → Matrix α' α ℂ) (B : Fin K → Fin J → Matrix β' β ℂ)
      (hB : ∑ k, ∑ j, (B k j)ᴴ * B k j = 1) (hA : ∀ k, ∑ l, (A k l)ᴴ * A k l = 1) :
      IsLOCC (fun (ρ : Matrix (α × β) (α × β) ℂ) =>
        ∑ k, ∑ j, ∑ l, kron (A k l) (B k j) * ρ * Matrix.conjTranspose (kron (A k l) (B k j)))
  /-- Composition of two LOCC protocols through any finite intermediate system. -/
  | comp {α β γ δ α' β' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype α']
      [Fintype β'] (Λ₁ : Matrix (α × β) (α × β) ℂ → Matrix (γ × δ) (γ × δ) ℂ)
      (Λ₂ : Matrix (γ × δ) (γ × δ) ℂ → Matrix (α' × β') (α' × β') ℂ) :
      IsLOCC Λ₁ → IsLOCC Λ₂ → IsLOCC (Λ₂ ∘ Λ₁)

end AntisymEnt


