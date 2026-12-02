-- Prove2me | Definitions.hex_c3.hex_93.Def_SquareMaximalityPalomar_Public
-- name    : SquareMaximalityPalomar_Public
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:53:29.463446+00:00
-- url     : https://prove2.me/theorems/c393ccba-31c6-5609-8f63-b4f6f400883e
-- title:
--   Public
-- statement:
--   Definitions and structural lemmas for Public, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximalityPalomar/Public.lean

import Mathlib
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximalityPalomar
abbrev Point := ℤ × ℤ
noncomputable def rectangle (a b : ℤ) (r s : ℕ) : Finset Point :=
  (Finset.Ico a (a + r)).product (Finset.Ico b (b + s))
def manhattanDist (p q : Point) : ℕ :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs
@[simp]
theorem manhattanDist_self (p : Point) : manhattanDist p p = 0 := by
  simp [manhattanDist]
theorem manhattanDist_comm (p q : Point) :
    manhattanDist p q = manhattanDist q p := by
  simp only [manhattanDist]
  congr 1
  · rw [show q.1 - p.1 = -(p.1 - q.1) by omega, Int.natAbs_neg]
  · rw [show q.2 - p.2 = -(p.2 - q.2) by omega, Int.natAbs_neg]
def squareLattice : SimpleGraph Point where
  Adj p q := manhattanDist p q = 1
  symm.symm p q h := by
    calc
      manhattanDist q p = manhattanDist p q := manhattanDist_comm q p
      _ = 1 := h
  loopless.irrefl p h := by
    simp only [manhattanDist_self, zero_ne_one] at h
def inducedGrid (S : Finset Point) : SimpleGraph {p : Point // p ∈ S} :=
  squareLattice.comap Subtype.val
noncomputable def treeCount {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}
noncomputable def tau (S : Finset Point) : ℕ :=
  treeCount (inducedGrid S)
noncomputable def tauRect (r s : ℕ) : ℕ :=
  tau (rectangle 0 0 r s)
def IsLatticeSquare (S : Finset Point) (n : ℕ) : Prop :=
  ∃ a b : ℤ, S = rectangle a b n n
end SquareMaximalityPalomar


