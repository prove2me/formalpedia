-- Prove2me | solution 1 for P08A_ExplicitHornEncodingSize
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:08:53.895059+00:00
-- url     : https://prove2.me/submissions/bf71a3ce-3bc2-4d70-bde9-1708870b046a

import Definitions.hex_7f.hex_7f.Def_P08A_HornProjectionSize
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace P08A

open Classical

theorem mem_spec_clauses_at {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) (j : Fin m)
    (c : HClause (GraphVar n m 0)) :
    c ∈ SpecClausesAt spec j ↔
      match spec j with
      | none => c = ⟨{OutputVar j}, none⟩
      | some t =>
          (∃ i ∈ t, c = ⟨{OutputVar j}, some (InputVar i)⟩) ∨
            c = ⟨t.image InputVar, some (OutputVar j)⟩ := by
  cases hs : spec j <;>
    simp [SpecClausesAt, hs, List.mem_append, Finset.mem_toList, eq_comm]

theorem spec_clause_set_eq_list {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    SpecClauseSet spec = {c | c ∈ SpecClauseList spec} := by
  ext c
  simp only [SpecClauseSet, Set.mem_setOf_eq, SpecClauseList,
    List.mem_flatMap, Finset.mem_toList]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ j, (mem_spec_clauses_at spec j c).2 hj⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨j, (mem_spec_clauses_at spec j c).1 hj⟩

theorem spec_cnf_iff {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n)))
    (x : Fin n → Bool) (y : Fin m → Bool) :
    CNFSat (SpecClauseSet spec) (Assign x y (@ZeroAux n m)) ↔
      ∀ j, y j = SpecValue (spec j) x := by
  constructor
  · intro h j
    cases hs : spec j with
    | none =>
      let c : HClause (GraphVar n m 0) := ⟨{OutputVar j}, none⟩
      have hc : c ∈ SpecClauseSet spec := ⟨j, by simp [c, hs]⟩
      have hcl := h c hc
      by_cases hy : y j = true
      · have hp : ∀ v ∈ c.premises, Assign x y (@ZeroAux n m) v = true := by
          intro v hv
          simp [c, OutputVar] at hv
          subst v
          exact hy
        have : False := hcl hp
        exact False.elim this
      · have hyfalse : y j = false := by cases hbit : y j <;> simp_all
        simp [SpecValue, hyfalse]
    | some t =>
      have himp : ∀ i ∈ t, y j = true → x i = true := by
        intro i hi hy
        let c : HClause (GraphVar n m 0) := ⟨{OutputVar j}, some (InputVar i)⟩
        have hc : c ∈ SpecClauseSet spec := by
          change ∃ j', match spec j' with
            | none => c = ⟨{OutputVar j'}, none⟩
            | some t' =>
                (∃ i' ∈ t', c = ⟨{OutputVar j'}, some (InputVar i')⟩) ∨
                  c = ⟨t'.image InputVar, some (OutputVar j')⟩
          refine ⟨j, ?_⟩
          rw [hs]
          exact Or.inl ⟨i, hi, rfl⟩
        have hcl := h c hc
        apply hcl
        intro v hv
        simp [c, OutputVar] at hv
        subst v
        exact hy
      have hfinal : (∀ i ∈ t, x i = true) → y j = true := by
        intro hall
        let c : HClause (GraphVar n m 0) := ⟨t.image InputVar, some (OutputVar j)⟩
        have hc : c ∈ SpecClauseSet spec := by
          exact ⟨j, by simp [c, hs]⟩
        have hcl := h c hc
        apply hcl
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact hall i hi
      cases hy : y j
      · have hnot : ¬∀ i ∈ t, x i = true := by
          intro hall
          have := hfinal hall
          simp [hy] at this
        change false = ConjOn t x
        unfold ConjOn
        rw [if_neg hnot]
      · have hall : ∀ i ∈ t, x i = true := by
          intro i hi
          exact himp i hi hy
        change true = ConjOn t x
        unfold ConjOn
        rw [if_pos hall]
  · intro hout c hc
    change ∃ j, match spec j with
      | none => c = ⟨{OutputVar j}, none⟩
      | some t =>
          (∃ i ∈ t, c = ⟨{OutputVar j}, some (InputVar i)⟩) ∨
            c = ⟨t.image InputVar, some (OutputVar j)⟩ at hc
    rcases hc with ⟨j, hj⟩
    cases hs : spec j with
    | none =>
      simp only [hs] at hj
      have hceq : c = ⟨{OutputVar j}, none⟩ := hj
      subst c
      have hy : y j = false := by simpa [SpecValue, hs] using hout j
      change (∀ v ∈ ({OutputVar j} : Finset (GraphVar n m 0)),
        Assign x y (@ZeroAux n m) v = true) → False
      intro hp
      have hbit : y j = true := by
        have hv := hp (OutputVar j) (by simp [OutputVar])
        simpa [Assign, OutputVar] using hv
      simp [hy] at hbit
    | some t =>
      simp only [hs] at hj
      rcases hj with hsingle | hfinal
      · obtain ⟨i, hi, hceq⟩ := hsingle
        subst c
        have houtj : y j = ConjOn t x := by
          simpa [SpecValue, hs] using hout j
        change (∀ v ∈ ({OutputVar j} : Finset (GraphVar n m 0)),
          Assign x y (@ZeroAux n m) v = true) →
            Assign x y (@ZeroAux n m) (InputVar i) = true
        intro hp
        have hy : y j = true := by
          have hv := hp (OutputVar j) (by simp [OutputVar])
          simpa [Assign, OutputVar] using hv
        have hconj : ConjOn t x = true := by rw [← houtj, hy]
        have hall : ∀ i ∈ t, x i = true := by
          simpa [ConjOn] using hconj
        have hxi := hall i hi
        simpa [Assign, InputVar] using hxi
      · subst c
        have houtj : y j = ConjOn t x := by
          simpa [SpecValue, hs] using hout j
        change (∀ v ∈ t.image InputVar, Assign x y (@ZeroAux n m) v = true) →
          Assign x y (@ZeroAux n m) (OutputVar j) = true
        intro hp
        have hall : ∀ i ∈ t, x i = true := by
          intro i hi
          have hv := hp (InputVar i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          simpa [Assign, InputVar] using hv
        have hconj : ConjOn t x = true := by
          change (if ∀ i ∈ t, x i = true then true else false) = true
          rw [if_pos hall]
        have hy : y j = true := by rw [houtj]; exact hconj
        simpa [Assign, OutputVar] using hy

theorem spec_clauses_at_length {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) (j : Fin m) :
    (SpecClausesAt spec j).length =
      match spec j with
      | none => 1
      | some t => t.card + 1 := by
  cases hs : spec j <;> simp [SpecClausesAt, hs]

theorem spec_clauses_at_literal_count {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) (j : Fin m) :
    ((SpecClausesAt spec j).map ClauseLiteralCount).sum =
      match spec j with
      | none => 1
      | some t => 3 * t.card + 1 := by
  classical
  cases hs : spec j with
  | none => simp [SpecClausesAt, ClauseLiteralCount, hs]
  | some t =>
    have hcard : (t.image (InputVar (n := n) (m := m))).card = t.card :=
      Finset.card_image_iff.mpr (by
        intro i hi j hj hij
        exact Sum.inl.inj hij)
    simp [SpecClausesAt, ClauseLiteralCount, hs, hcard, Function.comp_def]
    omega

theorem clauseLiteralCount_append {α : Type}
    (a b : List (HClause α)) :
    ((a ++ b).map ClauseLiteralCount).sum =
      (a.map ClauseLiteralCount).sum + (b.map ClauseLiteralCount).sum := by
  simp [List.map_append, List.sum_append]

theorem clauseLiteralCount_flatMap {α β : Type}
    (l : List α) (g : α → List (HClause β)) :
    ((l.flatMap g).map ClauseLiteralCount).sum =
      (l.map fun a => ((g a).map ClauseLiteralCount).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, clauseLiteralCount_append, ih]
    simp

theorem spec_clause_list_length_le {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    (SpecClauseList spec).length ≤ m * (n + 1) := by
  calc
    (SpecClauseList spec).length =
        (Finset.univ.toList.map fun j => (SpecClausesAt spec j).length).sum := by
          simp [SpecClauseList]
    _ ≤ (Finset.univ.toList.map fun _ : Fin m => n + 1).sum := by
          apply List.sum_le_sum
          intro j hj
          cases hs : spec j with
          | none => simp [spec_clauses_at_length, hs]
          | some t =>
            have hcard : t.card ≤ n := by
              calc
                t.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ t)
                _ = n := by simp
            simpa [spec_clauses_at_length, hs] using
              Nat.add_le_add_right hcard 1
    _ = m * (n + 1) := by simp

theorem spec_clause_list_literal_count_le {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    ((SpecClauseList spec).map ClauseLiteralCount).sum ≤ m * (3 * n + 1) := by
  calc
    ((SpecClauseList spec).map ClauseLiteralCount).sum =
        (Finset.univ.toList.map fun j =>
          ((SpecClausesAt spec j).map ClauseLiteralCount).sum).sum := by
            rw [SpecClauseList, clauseLiteralCount_flatMap]
    _ ≤ (Finset.univ.toList.map fun _ : Fin m => 3 * n + 1).sum := by
          apply List.sum_le_sum
          intro j hj
          cases hs : spec j with
          | none => simp [spec_clauses_at_literal_count, hs]
          | some t =>
            have hcard : t.card ≤ n := by
              calc
                t.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ t)
                _ = n := by simp
            simpa [spec_clauses_at_literal_count, hs] using
              Nat.add_le_add_right (Nat.mul_le_mul_left 3 hcard) 1
    _ = m * (3 * n + 1) := by simp

theorem solution {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    (∀ x y, (CNFSat {c | c ∈ SpecClauseList spec}
        (Assign x y (@ZeroAux n m)) ↔
      ∀ j, y j = SpecValue (spec j) x)) ∧
    (SpecClauseList spec).length ≤ m * (n + 1) ∧
    ((SpecClauseList spec).map ClauseLiteralCount).sum ≤ m * (3 * n + 1) := by
  refine ⟨?_, spec_clause_list_length_le spec, spec_clause_list_literal_count_le spec⟩
  intro x y
  rw [show {c | c ∈ SpecClauseList spec} = SpecClauseSet spec by
    exact (spec_clause_set_eq_list spec).symm]
  exact spec_cnf_iff spec x y
theorem P08A_ExplicitHornEncodingSize {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    (∀ x y, (CNFSat {c | c ∈ SpecClauseList spec}
        (Assign x y (@ZeroAux n m)) ↔
      ∀ j, y j = SpecValue (spec j) x)) ∧
    (SpecClauseList spec).length ≤ m * (n + 1) ∧
    ((SpecClauseList spec).map ClauseLiteralCount).sum ≤ m * (3 * n + 1) :=
  solution spec

end P08A

theorem solution {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    (∀ x y, (P08A.CNFSat {c | c ∈ P08A.SpecClauseList spec}
        (P08A.Assign x y (@P08A.ZeroAux n m)) ↔
      ∀ j, y j = P08A.SpecValue (spec j) x)) ∧
    (P08A.SpecClauseList spec).length ≤ m * (n + 1) ∧
    ((P08A.SpecClauseList spec).map P08A.ClauseLiteralCount).sum ≤ m * (3 * n + 1) :=
  P08A.solution spec

#print axioms P08A.P08A_ExplicitHornEncodingSize
#print axioms solution

