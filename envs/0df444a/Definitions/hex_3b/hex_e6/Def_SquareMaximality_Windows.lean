-- Prove2me | Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
-- name    : SquareMaximality_Windows
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:03:51.451511+00:00
-- url     : https://prove2.me/theorems/3be6f46b-fb56-5c8f-b714-ada2a2e2b5bd
-- title:
--   Windows
-- statement:
--   Definitions and structural lemmas for Windows, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean

import Mathlib
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Windows
def line (L : ℕ) : Finset ℕ := Finset.range (L + 1)
def window (t p : ℕ) : Finset ℕ := Finset.Icc t (t + p)
def validWindowStarts (L p : ℕ) : Finset ℕ :=
  (line L).filter fun t => t + p ≤ L
def meetingWindowStarts (L p : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (validWindowStarts L p).filter fun t => (window t p ∩ B).Nonempty
def rightBoundaryRun (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (line L).filter fun x => Finset.Icc x L ⊆ B
def internalRunStarts (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (line L).filter fun a =>
    0 < a ∧ a ∈ B ∧ a - 1 ∉ B ∧ a ∉ rightBoundaryRun L B
def intervalComponent (L : ℕ) (B : Finset ℕ) (a : ℕ) : Finset ℕ :=
  (Finset.Icc a L).filter fun x => Finset.Icc a x ⊆ B
def internalRuns (L : ℕ) (B : Finset ℕ) : Finset (Finset ℕ) :=
  (internalRunStarts L B).image (intervalComponent L B)
def approachStarts (L p a : ℕ) : Finset ℕ :=
  (validWindowStarts L p).filter fun t => t < a ∧ a ≤ t + p
def ordinaryChargedStarts (L p : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (validWindowStarts L p).filter fun t => t ∈ B ∧ t ∉ rightBoundaryRun L B
def rightChargedStarts (L p : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (validWindowStarts L p).filter fun t => t + p ∈ rightBoundaryRun L B
def internalChargedStarts (L p : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (internalRunStarts L B).biUnion (approachStarts L p)
end Windows
end SquareMaximality


