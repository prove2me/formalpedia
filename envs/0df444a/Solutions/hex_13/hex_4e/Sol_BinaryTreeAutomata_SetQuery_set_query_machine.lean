-- Prove2me | solution 1 for BinaryTreeAutomata.SetQuery.set_query_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:23:26.398817+00:00
-- url     : https://prove2.me/submissions/dad37cac-b17b-4617-8de5-c346e8833853

import Mathlib
import Definitions.hex_33.hex_b9.Def_BinaryTreeAutomata_SetQueries
import Theorems.hex_b9.hex_75.Thm_BinaryTreeAutomata_Automaton_uniform_acceptance_machine

namespace BinaryTreeAutomata
namespace Automaton

variable {L B : Type}

private theorem eval_compl (A : Automaton L B) (t : Term L B) :
    A.compl.eval t = A.eval t := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    change A.atNode b (A.compl.eval l) (A.compl.eval r) = A.atNode b (A.eval l) (A.eval r)
    rw [il,ir]

private theorem eval_intersect (A C : Automaton L B) (t : Term L B) :
    (A.intersect C).eval t = (A.eval t,C.eval t) := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    simp only [eval]
    rw [il,ir]
    rfl

def reached (A : Automaton (L × Bool) B) (t : Term L B) : Finset A.State := A.project.eval t

/-- Each state in the determinized projection is realized by an actual marking of this term. -/
theorem eval_project (A : Automaton (L × Bool) B) (t : Term L B) (q : A.State) :
    q ∈ A.reached t ↔ ∃ u, u.mapLeaves Prod.fst = t ∧ A.eval u = q := by
  induction t generalizing q with
  | leaf a =>
    change q ∈ ({A.atLeaf (a,false), A.atLeaf (a,true)} : Finset _) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.leaf (a,false),rfl,rfl⟩
      · exact ⟨.leaf (a,true),rfl,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      cases u with
      | leaf x =>
        rcases x with ⟨x,b⟩
        change Term.leaf x = Term.leaf a at hu
        cases hu
        cases b <;> simp [eval]
      | node => cases hu
  | node b l r il ir =>
    change q ∈ (A.reached l ×ˢ A.reached r).image (fun p => A.atNode b p.1 p.2) ↔ _
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x,y,⟨hx,hy⟩,he⟩
      obtain ⟨u,hu,rfl⟩ := (il x).mp hx
      obtain ⟨v,hv,rfl⟩ := (ir y).mp hy
      exact ⟨.node b u v,by simp [Term.mapLeaves,hu,hv],he⟩
    · rintro ⟨u,hu,rfl⟩
      cases u with
      | leaf => cases hu
      | node b' u v =>
        simp only [Term.mapLeaves,Term.node.injEq] at hu
        obtain ⟨rfl,rfl,rfl⟩ := hu
        exact ⟨A.eval u,A.eval v,⟨(il _).mpr ⟨_,rfl,rfl⟩,(ir _).mpr ⟨_,rfl,rfl⟩⟩,rfl⟩

def selectedLeaves (mark : L → Bool) : Term L B → ℕ
  | .leaf a => (mark a).toNat
  | .node _ l r => selectedLeaves mark l + selectedLeaves mark r

/-- The residue automaton computes a cardinality modulo the stated modulus on arbitrary shapes. -/
theorem eval_residues (mark : L → Bool) (a m : ℕ) (hm : 0 < m) (t : Term L B) :
    ((residues mark a m hm).eval t).val = selectedLeaves mark t % m := by
  induction t with
  | leaf => rfl
  | node b l r il ir =>
    change (((residues mark a m hm).eval l).val + ((residues mark a m hm).eval r).val) % m = _
    rw [il,ir,← Nat.add_mod]
    rfl

end Automaton

namespace SetQuery

theorem compile_correct {L B : Type} (p : SetQuery B L) (t : Term L B) :
    p.compile.accept (p.compile.eval t) = true ↔ p.Holds t := by
  induction p with
  | atom => rfl
  | neg p ih =>
    change (!(p.compile.accept (p.compile.compl.eval t))) = true ↔ ¬ p.Holds t
    rw [Automaton.eval_compl,← ih]
    cases p.compile.accept (p.compile.eval t) <;> decide
  | conj p q ip iq =>
    change (p.compile.intersect q.compile).accept ((p.compile.intersect q.compile).eval t) = true ↔ _
    rw [Automaton.eval_intersect]
    change (_ && _) = true ↔ p.Holds t ∧ q.Holds t
    rw [Bool.and_eq_true,ip,iq]
  | ex p ih =>
    change decide (∃ q ∈ p.compile.reached t, p.compile.accept q = true) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨q,hq,ha⟩
      obtain ⟨u,he,rfl⟩ := (Automaton.eval_project p.compile t q).mp hq
      exact ⟨u,he,(ih u).mp ha⟩
    · rintro ⟨u,he,hu⟩
      exact ⟨p.compile.eval u,(Automaton.eval_project p.compile t _).mpr ⟨u,he,rfl⟩,(ih u).mpr hu⟩

/-- The interpreter is fixed before the labels, primitive recognizers, query and term. -/
theorem certified_set_query_machine :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (p : SetQuery B L) (t : Term L B),
      ∃ answer : Bool, (answer = true ↔ p.Holds t) ∧
        HMBinPacking.OutputsWithin M (p.compile.acceptingTables t).encode [answer]
          (32 * (p.compile.states.length+1)^3 * (t.nodes+1)) := by
  obtain ⟨M,hM⟩ := Automaton.uniform_acceptance_machine
  exact ⟨M,fun L B p t => ⟨_,compile_correct p t,hM L B p.compile t⟩⟩

end SetQuery
end BinaryTreeAutomata

open BinaryTreeAutomata.SetQuery
open BinaryTreeAutomata

theorem solution :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (p : SetQuery B L) (t : Term L B),
      ∃ answer : Bool, (answer = true ↔ p.Holds t) ∧
        HMBinPacking.OutputsWithin M (p.compile.acceptingTables t).encode [answer]
          (32 * (p.compile.states.length+1)^3 * (t.nodes+1)) := by
  apply BinaryTreeAutomata.SetQuery.certified_set_query_machine <;> assumption
