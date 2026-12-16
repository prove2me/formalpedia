-- Prove2me | Definitions.hex_9b.hex_9c.Def_P10SparseModuloSeparation
-- name    : P10SparseModuloSeparation
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T19:52:10.830135+00:00
-- url     : https://prove2.me/theorems/9b9c723e-977c-5577-bd25-7cdd9f706d0d
-- title:
--   Collision-free residue encoding of sparse Boolean monomials — model
-- statement:
--   The existing public P10SparseResult definition supplies Boolean monomial supports, binary support codes, and the bound cap(n,k)=4(nk²+1). This proposition states that some positive modulus up to that bound is injective on a support of at most k monomials.
-- source:
--   P10 sparse-difference FBDD research; a private proof of this separation fact also appears in the accepted proof of https://prove2.me/theorems/8a1c7dd5-393e-5242-ad89-ac5f78c1fa29.

import Definitions.hex_84.hex_e4.Def_P10SparseResult

@[expose] public section

/-- A small integer modulus injectively encodes a sparse Boolean ANF support. -/
def P10SparseModuloSeparation : Prop :=
  ∀ (n k : ℕ) (A : SparseBDD.Support n), A.card ≤ k →
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ SparseBDD.cap n k ∧
      Set.InjOn (fun S : SparseBDD.Term n =>
        (SparseBDD.code S : ZMod p)) (A : Set (SparseBDD.Term n))


