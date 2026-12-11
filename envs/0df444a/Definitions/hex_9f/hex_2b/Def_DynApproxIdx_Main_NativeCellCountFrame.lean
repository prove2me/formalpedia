-- Prove2me | Definitions.hex_9f.hex_2b.Def_DynApproxIdx_Main_NativeCellCountFrame
-- name    : DynApproxIdx_Main_NativeCellCountFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:19:27.51269+00:00
-- url     : https://prove2.me/theorems/9f2bfc3b-a88e-5d3f-a99b-f30e562843fc
-- title:
--   Nonzero cells under a finite frame of changes
-- statement:
--   Changing a memory only on a finite set of addresses adds at most its size to the nonzero cells in any address set. The nonzero cells split over a set and its complement, agree on sets where the memories agree, and inside a finite set are at most its size.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run

namespace DynApproxIdx.Main.NativeCellCountFrame
open DynBrooks

/-- Nonzero cells inside an address set. -/
noncomputable def cellsIn {w : ℕ} (m : ℕ → BitVec w) (A : Set ℕ) : ℕ∞ := {a | a∈A ∧ m a ≠ 0}.encard

/-- Changing memory only on a finite set adds at most its size to the nonzero cells in any
address set, and the nonzero cells split over a set and its complement. -/
def Spec : Prop :=
  (∀ (w : ℕ) (m n : ℕ → BitVec w) (A : Set ℕ) (S : Finset ℕ),
    (∀a,a∉S → n a=m a) → cellsIn n A ≤ cellsIn m A+(S.card : ℕ∞)) ∧
  (∀ (w : ℕ) (m : ℕ → BitVec w) (A : Set ℕ),
    {a | m a ≠ 0}.encard=cellsIn m A+cellsIn m Aᶜ) ∧
  (∀ (w : ℕ) (m n : ℕ → BitVec w) (A : Set ℕ),
    (∀a∈A,n a=m a) → cellsIn n A=cellsIn m A) ∧
  (∀ (w : ℕ) (m : ℕ → BitVec w) (A : Finset ℕ),cellsIn m A ≤ (A.card : ℕ∞))
end DynApproxIdx.Main.NativeCellCountFrame


