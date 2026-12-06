-- Prove2me | Definitions.hex_ed.hex_ef.Def_SscCoverOracle
-- name    : SscCoverOracle
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.299769+00:00
-- url     : https://prove2.me/theorems/edef9223-44d1-5f5e-ad5d-5cb391c79a57
-- title:
--   Canonical cover membership by streamed counting queries
-- statement:
--   Two tests detect smaller and earlier covers of the same union. An inclusion–exclusion fold enumerates subsets depth first and an ordered bit representation supports a counter on the query universe.

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Ssc.CoverOracle

/-- At the first differing index the competing family selects the input set. -/
def earlierAt {m : ℕ} (S T : Finset (Fin m)) (i : Fin m) : Prop :=
  i∈T ∧ i∉S ∧ ∀ j < i, j∈T ↔ j∈S

def eligible {n m : ℕ} (sets : Fin m→Finset (Fin n)) (X : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun j=>sets j ⊆ X)

def fixedPrefix {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  insert i (S.filter (fun j=>j < i))

/-- Visit subsets depth first. Each recursive call receives one current set and one integer accumulator. -/
def foldTerms {n : ℕ} (term : Finset (Fin n)→ℤ) :
    List (Fin n) → Finset (Fin n) → ℤ → ℤ
  | [], D, acc => acc+term D
  | i::is, D, acc => foldTerms term is (insert i D) (foldTerms term is D acc)

def count {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) : ℤ :=
  foldTerms (fun D => (-1:ℤ)^D.card * ((J.filter (fun j=>Disjoint D (sets j))).card.choose r : ℤ))
    (W.sort (·≤·)) ∅ 0

def prefixTest {n m : ℕ} (sets : Fin m→Finset (Fin n)) (X : Finset (Fin n)) (S : Finset (Fin m)) (i : Fin m) : Bool :=
  let P := fixedPrefix S i
  decide (i∉S ∧ sets i⊆X ∧ P.card ≤ S.card) &&
    decide (0 < count sets (X\Ssc.covered sets P) ((eligible sets X).filter (fun j=>i < j)) (S.card-P.card))

/-- A smaller cover, or one earlier cover of the same size, rules out canonicality. -/
def member {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) : Bool :=
  let X := Ssc.covered sets S
  !((List.range S.card).any (fun r=>decide (0 < count sets X (eligible sets X) r)) ||
    (List.finRange m).any (prefixTest sets X S))

/-- A bit string selects a subset in the order of the query universe. -/
def decodeSubset {n : ℕ} : List (Fin n)→List Bool→Finset (Fin n)
  | i::more,yes::bits => if yes then insert i (decodeSubset more bits) else decodeSubset more bits
  | _,_ => ∅

/-- One universe per possible counting test. Early successful tests may terminate the search sooner. -/
def queryWindows {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) : List (Finset (Fin n)) :=
  let X := Ssc.covered sets S
  List.replicate S.card X++(List.finRange m).map (fun i=>X\Ssc.covered sets (fixedPrefix S i))

theorem eligible_iff {n m : ℕ} (sets : Fin m→Finset (Fin n)) {T : Finset (Fin m)} {X : Finset (Fin n)} :
    T ⊆ Ssc.CoverOracle.eligible sets X ↔ Ssc.covered sets T ⊆ X := by
  simp [Ssc.CoverOracle.eligible,Finset.subset_iff,Ssc.covered,Finset.mem_biUnion]
  aesop

theorem covered_union {n m : ℕ} (sets : Fin m→Finset (Fin n)) (P A : Finset (Fin m)) :
    Ssc.covered sets (P∪A)=Ssc.covered sets P∪Ssc.covered sets A := Finset.union_biUnion

end Ssc.CoverOracle


