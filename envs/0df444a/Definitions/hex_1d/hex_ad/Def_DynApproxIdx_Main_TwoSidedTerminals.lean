-- Prove2me | Definitions.hex_1d.hex_ad.Def_DynApproxIdx_Main_TwoSidedTerminals
-- name    : DynApproxIdx_Main_TwoSidedTerminals
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:35:38.85238+00:00
-- url     : https://prove2.me/theorems/1dada2c5-ffcf-5246-a3ca-e8b7b590f22e
-- title:
--   Two-sided terminal positions and rectangle matching under deletions
-- statement:
--   Given one-sided terminal coordinates and interval queries realizing the two one-sided costs, rectangle queries on the paired terminal copies report precisely the live identifiers whose costs sum to at most k. Deleting the precomputed list of copies gives a valid range-report operation sequence and removes exactly that ID. A c^i one-sided multiplicity bound becomes (k+1)c^k. One-sided work bounds with factorial denominators convolve to the corresponding bound with twice the base.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, proof of Corollary 6.10.

import Definitions.hex_6c.hex_da.Def_DynApproxIdx_Main_RangeReport

namespace DynApproxIdx.Main.TerminalPairs

/-- Inclusive one-dimensional terminal range. Distinct indices can represent equal ranges. -/
abbrev Window := ℕ × ℕ
abbrev Point := ℕ × ℕ × ℕ

def covers (W : Window) (x : ℕ) : Prop := W.1 ≤ x ∧ x ≤ W.2

instance (W : Window) (x : ℕ) : Decidable (covers W x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The matching pairs of a terminal position and a range position. Indexing the lists
preserves multiplicity even for repeated ranges and repeated coordinates. -/
def axisHits (xs : List ℕ) (Q : List Window) : Finset (Fin xs.length × Fin Q.length) :=
  Finset.univ.filter fun ij => covers Q[ij.2] xs[ij.1]

/-- Every pair of terminal copies for the same identifier yields one labeled point. -/
def points (ids : List ℕ) (left right : ℕ → List ℕ) : List Point :=
  ids.flatMap fun id => (left id).flatMap fun x => (right id).map fun y => (x,y,id)

/-- Live physical point identifiers in the deletion-only range reporting interface. -/
def active (pts : List Point) (live : Set ℕ) : Set ℕ :=
  {i | ∃ pt, pts[i]?=some pt ∧ pt.2.2∈live}

/-- Output IDs obtained by projecting the point identifiers returned by the rectangles. -/
def answers (pts : List Point) (live : Set ℕ) (L R : List Window) : Set ℕ :=
  {id | ∃ A∈L, ∃ B∈R, ∃ i∈inRect pts (active pts live) A.1 A.2 B.1 B.2,
    ∃ pt, pts[i]?=some pt ∧ pt.2.2=id}

/-- Rectangle reports charged to an individual identifier. Each occurrence of a point
and each occurrence of a range on either axis has its own index. -/
def rowHits (xs ys : List ℕ) (L R : List Window) :
    Finset ((Fin xs.length × Fin L.length) × (Fin ys.length × Fin R.length)) :=
  Finset.univ.filter fun ij => covers L[ij.1.2] xs[ij.1.1] ∧ covers R[ij.2.2] ys[ij.2.1]

/-- The list of point identifiers associated with one dictionary ID. -/
def copyIndices (pts : List Point) (id : ℕ) : List ℕ :=
  (List.range pts.length).filter fun i => (pts[i]?).any (fun pt => pt.2.2=id)

/-- A missing cost denotes a one-sided query with no admissible prefix or suffix. -/
def affordable (cost : Option ℕ) (k : ℕ) : Prop := ∃ d, cost=some d ∧ d≤k

def joint (a b : Option ℕ) (k : ℕ) : Prop :=
  ∃ x y, a=some x ∧ b=some y ∧ x+y≤k

noncomputable def axisWork (k : ℕ) (b : ℝ) : ℝ := b^k / (k.factorial : ℝ)

end DynApproxIdx.Main.TerminalPairs


