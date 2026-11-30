-- Prove2me | Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
-- name    : FactorialHypergraph_CRTCover
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:30:10.956079+00:00
-- url     : https://prove2.me/theorems/6b1cbee5-7f7f-587c-9134-75fc1d031893
-- title:
--   CRTCover
-- statement:
--   Definitions and structural lemmas for CRTCover, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CRTCover.lean

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
variable {L : ℕ}
namespace RainbowCover
end RainbowCover
structure CoveringSystem (L : ℕ) where
  /-- The primes making up the (squarefree) modulus. -/
  Q : Finset ℕ
  /-- The common residue class. -/
  A : ℕ
  prime_mem : ∀ q ∈ Q, Nat.Prime q
  lt_mem : ∀ q ∈ Q, L < q
  mem_lt_factorial : ∀ q ∈ Q, q < L.factorial
  coprime : Nat.Coprime A (∏ q ∈ Q, q)
  hits : ∀ q ∈ Q, ∃ k ∈ V L, A ≡ k.factorial [MOD q]
  covered : ∀ k ∈ V L, ∃ q ∈ Q, A ≡ k.factorial [MOD q]
namespace CoveringSystem
def modulus (S : CoveringSystem L) : ℕ := ∏ q ∈ S.Q, q
end CoveringSystem
def coveringModuli (L : ℕ) : Set ℕ := {M | ∃ S : CoveringSystem L, S.modulus = M}
noncomputable def Mmin (L : ℕ) : ℕ := sInf (coveringModuli L)
end FactorialHypergraph


