-- Prove2me | Definitions.hex_88.hex_43.Def_P08_ThreeBitCapsModel
-- name    : P08_ThreeBitCapsModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:03:40.475816+00:00
-- url     : https://prove2.me/theorems/884361a1-cf59-51ef-97e0-0de7e5f3ba27
-- title:
--   Caps, affine fibers and XOR dependencies on nonzero three-bit vectors
-- statement:
--   Labels are three-bit vectors, written as integers 0 through 7. A cap excludes 0 and contains no XOR of two distinct members. The model defines the seven nonzero labels, their cap families by cardinality, the binary dot product, its fibers at one, and a list of the seven extremal sets.
-- source:
--   Combined three-bit cap and four-mask dependency arguments. The classification is a classical finite-geometry fact, verified here by finite enumeration.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

namespace ThreeBitCaps

abbrev V := BitVec 3

def labels : Finset V := {1,2,3,4,5,6,7}

def Cap (s : Finset V) : Prop :=
  0 ∉ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (a ^^^ b) ∉ s

instance (s : Finset V) : Decidable (Cap s) := by
  unfold Cap
  infer_instance

def caps : Finset (Finset V) := labels.powerset.filter Cap

def ofSize (n : Nat) : Finset (Finset V) := caps.filter fun s => s.card = n

def dot (m x : V) : Bool :=
  ((m[0] && x[0]) ^^ (m[1] && x[1])) ^^ (m[2] && x[2])

/-- The fiber at one, not the linear plane through zero. -/
def affine (m : V) : Finset V := labels.filter fun x => dot m x = true

def displayed : Finset (Finset V) :=
  {{1,3,5,7}, {2,3,6,7}, {1,2,5,6}, {4,5,6,7}, {1,3,4,6}, {2,3,4,5}, {1,2,4,7}}

def xorSum (s : Finset V) : V := s.fold (· ^^^ ·) 0 id

/-- Historical indexing of the seven masks by 0 through 6. -/
def val (a : Fin 7) : Nat := a.val + 1
def tri (a b c : Fin 7) : Nat := val a ^^^ val b ^^^ val c
def four (a b c d : Fin 7) : Nat := val a ^^^ val b ^^^ val c ^^^ val d

def Dependency : Prop :=
  ∀ a b c d : Fin 7, a < b → b < c → c < d →
    tri a b c = 0 ∨ tri a b d = 0 ∨ tri a c d = 0 ∨ tri b c d = 0 ∨ four a b c d = 0

def Statement : Prop :=
  (∀ s : Finset V, Cap s → s.card ≤ 4) ∧
  (∀ s : Finset V, (Cap s ∧ s.card = 4) ↔ s ∈ displayed) ∧
  displayed.card = 7 ∧ displayed = labels.image affine ∧
  (∀ m : V, m ≠ 0 → ∀ x : V, x ∈ affine m ↔ dot m x = true) ∧
  (∀ m n : V, m ≠ 0 → n ≠ 0 → affine m = affine n → m = n) ∧
  (∀ s : Finset V, Cap s → s.card = 4 → xorSum s = 0) ∧
  (∀ n : Nat, ∀ s : Finset V, s ∈ ofSize n ↔ Cap s ∧ s.card = n) ∧
  [0,1,2,3,4].map (fun n => (ofSize n).card) = [1,7,21,28,7] ∧ Dependency

end ThreeBitCaps


