-- Prove2me | Definitions.hex_98.hex_fa.Def_BinaryTreeAutomata_RelationalTerms
-- name    : BinaryTreeAutomata_RelationalTerms
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-11-28T11:59:43.824308+00:00
-- url     : https://prove2.me/theorems/98fa3002-974c-59d4-8f89-76345219f906
-- title:
--   Binary relational terms and finite automata for selecting a related pair
-- statement:
--   A leaf position is an occurrence, so two leaves may have identical labels and still denote different elements. Each internal operation recolors its left and right children and inserts specified directed pairs between color classes across the children. The definitions give the resulting binary relation and a finite bottom-up automaton that tracks the colors of two selected sets and recognizes a related pair.
-- source:
--   Finite relational terms used in the constructive proof of Courcelle’s theorem for CMSO₂. Application to Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Theorem 2.8, pp. 16–17.

import Mathlib
import Definitions.hex_98.hex_be.Def_BinaryTreeAutomata_ExplicitAutomata

namespace BinaryTreeAutomata

namespace Term

/-- Positions distinguish equal labels belonging to different elements. -/
def Pos {L B : Type} : Term L B → Type
  | .leaf _ => Unit
  | .node _ l r => l.Pos ⊕ r.Pos

def labelAt {L B : Type} : (t : Term L B) → t.Pos → L
  | .leaf a, _ => a
  | .node _ l r, .inl i => l.labelAt i
  | .node _ l r, .inr j => r.labelAt j

end Term

namespace Relational

/-- Recolor the two disjoint sides of a term and insert directed pairs across them.
All tests use child colors, prior to recoloring. -/
structure Join (k : ℕ) where
  left : Fin k → Fin k
  right : Fin k → Fin k
  forward : Fin k → Fin k → Bool
  backward : Fin k → Fin k → Bool

variable {L : Type} {k : ℕ}

def color (base : L → Fin k) : (t : Term L (Join k)) → t.Pos → Fin k
  | .leaf a, _ => base a
  | .node b l _, .inl x => b.left (color base l x)
  | .node b _ r, .inr y => b.right (color base r y)

def relation (base : L → Fin k) : (t : Term L (Join k)) → t.Pos → t.Pos → Prop
  | .leaf _, _, _ => False
  | .node _ l _, .inl x, .inl y => relation base l x y
  | .node _ _ r, .inr x, .inr y => relation base r x y
  | .node b l r, .inl x, .inr y => b.forward (color base l x) (color base r y) = true
  | .node b l r, .inr y, .inl x => b.backward (color base r y) (color base l x) = true

private def subsets (k : ℕ) := (List.finRange k).sublists.map List.toFinset

private theorem subset_mem (S : Finset (Fin k)) : S ∈ subsets k := by
  apply List.mem_map.mpr
  refine ⟨(List.finRange k).filter (fun i => decide (i ∈ S)),List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext i
  simp

abbrev State (k : ℕ) := Finset (Fin k) × Finset (Fin k) × Bool

def markedColors (base : L → Fin k) (test : L → Bool) (a : L) : Finset (Fin k) :=
  if test a then {base a} else ∅

def cross (f : Fin k → Fin k → Bool) (P Q : Finset (Fin k)) : Bool :=
  decide (∃ i ∈ P, ∃ j ∈ Q, f i j = true)

def merge (b : Join k) (x y : State k) : State k :=
  (x.1.image b.left ∪ y.1.image b.right,
   x.2.1.image b.left ∪ y.2.1.image b.right,
   x.2.2 || y.2.2 || cross b.forward x.1 y.2.1 || cross b.backward y.1 x.2.1)

/-- Recognize a pair in the relation, with its ends independently selected by leaf predicates. -/
def recognizer (base : L → Fin k) (p q : L → Bool) : Automaton L (Join k) where
  State := State k
  decState := inferInstance
  states := (subsets k).flatMap fun x => (subsets k).flatMap fun y => [(x,y,false),(x,y,true)]
  complete := by
    rintro ⟨x,y,b⟩
    apply List.mem_flatMap.mpr
    refine ⟨x,subset_mem x,List.mem_flatMap.mpr ⟨y,subset_mem y,?_⟩⟩
    cases b <;> simp
  atLeaf a := (markedColors base p a,markedColors base q a,false)
  atNode := merge
  accept x := x.2.2

end Relational
end BinaryTreeAutomata


