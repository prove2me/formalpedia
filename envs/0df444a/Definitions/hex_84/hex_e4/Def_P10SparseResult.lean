-- Prove2me | Definitions.hex_84.hex_e4.Def_P10SparseResult
-- name    : P10SparseResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:13:51.10502+00:00
-- url     : https://prove2.me/theorems/84e421ab-4c17-590e-adbe-adf1cfc4211c
-- title:
--   Small cyclic tables suffice for sparse-difference FBDD equivalence — model
-- statement:
--   The algebraic normal form is defined by symmetric difference and squarefree insertion, as a semantic sparsity promise only. The actual test uses gate tables indexed by residues, shifted by powers of two on the two outgoing edges. Its cap is explicit.
-- source:
--   P10, 20261209T224115Z.

module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Erase
@[expose] public section
set_option Elab.async false
namespace SparseBDD
open Finset
abbrev F := ZMod 2
abbrev Term (n : ℕ) := Finset (Fin n)
abbrev Support (n : ℕ) := Finset (Term n)
abbrev X (n : ℕ) := Fin n → Bool
variable {n m s : ℕ}
inductive Op (n s : ℕ)
  | out (b : Bool)
  | test (i : Fin n) (l r : Fin s)

/-- The live sets may be computed bottom-up by union. Siblings may share nodes.
The tested coordinate is absent on both outgoing subgraphs. -/
structure Dag (n s : ℕ) where
  root : Fin s
  op : Fin s → Op n s
  live : Fin s → Finset (Fin n)
  ok : ∀ j, match op j with
    | .out _ => live j = ∅
    | .test i l r => l < j ∧ r < j ∧ i ∈ live j ∧
        live l ⊆ (live j).erase i ∧ live r ⊆ (live j).erase i

def readAt (D : Dag n s) (x : X n) : ℕ → Fin s → Bool
  | 0,_ => false
  | h+1,j => match D.op j with
    | .out b => b
    | .test i l r => if x i then readAt D x h r else readAt D x h l

def eval (D : Dag n s) (x : X n) := readAt D x s D.root


/-- Specification only: the algorithm does not expand the algebraic normal form. -/
def anfAt (D : Dag n s) : ℕ → Fin s → Support n
  | 0,_ => ∅
  | h+1,j => match D.op j with
    | .out b => if b then {∅} else ∅
    | .test i l r => symmDiff (anfAt D h l)
        ((symmDiff (anfAt D h l) (anfAt D h r)).image (insert i))

def diff (D : Dag n s) (G : Dag n m) : Support n := symmDiff (anfAt D s D.root) (anfAt G m G.root)

def code (S : Term n) : ℕ := ∑ i ∈ S, 2^i.val

/-- Table on residue slots, not a univariate dense vector of exponential length. -/
def slots (D : Dag n s) (p : ℕ) : ℕ → Fin s → ZMod p → F
  | 0,_,_ => 0
  | h+1,j,r => match D.op j with
    | .out b => if b then (if r=0 then 1 else 0) else 0
    | .test i l u =>
        let v := r - 2^i.val
        slots D p h l r + (slots D p h l v + slots D p h u v)

def cap (n k : ℕ) := 4*(n*(k*k)+1)
def Agrees (D : Dag n s) (G : Dag n m) (k : ℕ) :=
  ∀ p, 1 ≤ p → p ≤ cap n k → ∀ r : ZMod p, slots D p s D.root r = slots G p m G.root r

def PIT := ∀ n s m (D : Dag n s) (G : Dag n m) k, (diff D G).card ≤ k →
    (Agrees D G k ↔ ∀ x, eval D x = eval G x)
end SparseBDD


