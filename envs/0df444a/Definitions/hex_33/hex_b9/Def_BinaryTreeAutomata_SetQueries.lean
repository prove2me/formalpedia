-- Prove2me | Definitions.hex_33.hex_b9.Def_BinaryTreeAutomata_SetQueries
-- name    : BinaryTreeAutomata_SetQueries
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:57:55.727874+00:00
-- url     : https://prove2.me/theorems/33b97fa0-83e4-5502-a981-e4c5aba78f81
-- title:
--   Effective Boolean operations, set projection, and modular counters on binary terms
-- statement:
--   Negation changes the acceptance test, intersection takes product states, and existential projection enumerates the possible subsets of states after forgetting one independent bit at every leaf. Modular counters count leaves satisfying a label test. Set queries assemble the first three operations over primitive recognizers.
-- source:
--   Auxiliary constructions for Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Theorem 2.8, pp. 16-17.

import Mathlib
import Definitions.hex_98.hex_be.Def_BinaryTreeAutomata_ExplicitAutomata

namespace BinaryTreeAutomata
namespace Automaton

variable {L B : Type}

def compl (A : Automaton L B) : Automaton L B :=
  { A with accept := fun q => !(A.accept q) }

def intersect (A C : Automaton L B) : Automaton L B where
  State := A.State × C.State
  decState := inferInstance
  states := A.states.flatMap fun p => C.states.map fun q => (p,q)
  complete := by
    rintro ⟨p,q⟩
    exact List.mem_flatMap.mpr ⟨p,A.complete p,List.mem_map.mpr ⟨q,C.complete q,rfl⟩⟩
  atLeaf a := (A.atLeaf a, C.atLeaf a)
  atNode b x y := (A.atNode b x.1 y.1, C.atNode b x.2 y.2)
  accept q := A.accept q.1 && C.accept q.2

/-- Existentially project one set of leaf occurrences. Determinization retains the set
of all reachable states after the hidden bit has been forgotten. -/
def project (A : Automaton (L × Bool) B) : Automaton L B where
  State := Finset A.State
  decState := inferInstance
  states := A.states.sublists.map List.toFinset
  complete := by
    intro S
    apply List.mem_map.mpr
    refine ⟨A.states.filter (fun s => decide (s ∈ S)), List.mem_sublists.mpr (List.filter_sublist), ?_⟩
    ext s
    simp [A.complete s]
  atLeaf a := {A.atLeaf (a,false), A.atLeaf (a,true)}
  atNode b P Q := (P ×ˢ Q).image fun xy => A.atNode b xy.1 xy.2
  accept P := decide (∃ q ∈ P, A.accept q = true)

/-- Modular cardinality of the set of leaves selected by a label predicate. -/
def residues (mark : L → Bool) (a m : ℕ) (hm : 0 < m) : Automaton L B where
  State := Fin m
  decState := inferInstance
  states := List.finRange m
  complete := by simp
  atLeaf x := ⟨(mark x).toNat % m, Nat.mod_lt _ hm⟩
  atNode _ p q := ⟨(p.val + q.val) % m, Nat.mod_lt _ hm⟩
  accept p := decide (p.val = a)

end Automaton

/-- Boolean operations and existential set quantification over supplied atomic recognizers.
A marking assigns one bit independently to every leaf occurrence. -/
inductive SetQuery (B : Type) : Type → Type 1 where
  | atom {L : Type} (A : Automaton L B) : SetQuery B L
  | neg {L : Type} (p : SetQuery B L) : SetQuery B L
  | conj {L : Type} (p q : SetQuery B L) : SetQuery B L
  | ex {L : Type} (p : SetQuery B (L × Bool)) : SetQuery B L

namespace SetQuery

variable {B : Type}

def Holds : {L : Type} → SetQuery B L → Term L B → Prop
  | _, .atom A, t => A.accept (A.eval t) = true
  | _, .neg p, t => ¬ p.Holds t
  | _, .conj p q, t => p.Holds t ∧ q.Holds t
  | _, .ex p, t => ∃ u, u.mapLeaves Prod.fst = t ∧ p.Holds u

def compile : {L : Type} → SetQuery B L → Automaton L B
  | _, .atom A => A
  | _, .neg p => p.compile.compl
  | _, .conj p q => p.compile.intersect q.compile
  | _, .ex p => p.compile.project

end SetQuery
end BinaryTreeAutomata


