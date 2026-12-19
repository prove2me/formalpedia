-- Prove2me | Definitions.hex_8e.hex_a5.Def_P06_EncodedRowsModel
-- name    : P06_EncodedRowsModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:45:40.489948+00:00
-- url     : https://prove2.me/theorems/8ea5e65f-9dc4-5ad6-bc8c-77e3a046ace8
-- title:
--   Executable encoded query graph rows
-- statement:
--   A self-contained finite query graph with a constructive node-code bijection, complete code enumeration, normalized compressed transitions, executable encoded adjacency rows, a strict rank decrease on queried row edges, and a root encoded-trace length bound.
-- source:
--   Formalized from P06 query-DAG research artifacts; no originality claim.

import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases


namespace QueryDAG.FiniteGridChecker

abbrev Literal := Nat × Bool
abbrev CNF := List (List Literal)
abbrev Assignment := Nat → Bool

def literalSatisfied (a : Assignment) (lit : Literal) : Bool :=
  a lit.1 == lit.2

def clauseSatisfied (a : Assignment) : List Literal → Bool
  | [] => false
  | lit :: rest => literalSatisfied a lit || clauseSatisfied a rest

def cnfSatisfied (a : Assignment) : CNF → Bool
  | [] => true
  | clause :: rest => clauseSatisfied a clause && cnfSatisfied a rest

def maxWidth : CNF → Nat
  | [] => 0
  | clause :: rest => max clause.length (maxWidth rest)

theorem clause_length_le_maxWidth (cnf : CNF) (clause : List Literal)
    (h : clause ∈ cnf) : clause.length ≤ maxWidth cnf := by
  induction cnf with
  | nil => simp at h
  | cons first rest ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)

theorem head_drop_mem {α : Type*} (xs : List α) (i : Nat)
    (head : α) (tail : List α) (h : xs.drop i = head :: tail) : head ∈ xs := by
  induction i generalizing xs with
  | zero => simp at h; simpa [h]
  | succ i ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
          have h' : xs.drop i = head :: tail := by simpa using h
          exact List.mem_cons_of_mem x (ih xs h')

/-- Finite query/checker graph: clause and literal coordinates, with two
explicit terminal nodes. -/
inductive Node (clauseCount width : Nat) where
  | grid (i : Fin (clauseCount + 1)) (j : Fin (width + 1))
  | poison
  | ordinary
  deriving DecidableEq, Repr

def nodeEquiv (clauseCount width : Nat) :
    Node clauseCount width ≃ (Fin (clauseCount + 1) × Fin (width + 1)) ⊕ Bool where
  toFun
    | .grid i j => Sum.inl (i, j)
    | .poison => Sum.inr true
    | .ordinary => Sum.inr false
  invFun
    | .inl (i, j) => .grid i j
    | .inr true => .poison
    | .inr false => .ordinary
  left_inv := by intro n; cases n <;> rfl
  right_inv := by
    intro x
    cases x with
    | inl pair => cases pair; rfl
    | inr b => cases b <;> rfl

instance (clauseCount width : Nat) : Fintype (Node clauseCount width) :=
  Fintype.ofEquiv _ (nodeEquiv clauseCount width).symm

theorem node_card (clauseCount width : Nat) :
    Fintype.card (Node clauseCount width) = (clauseCount + 1) * (width + 1) + 2 := by
  rw [Fintype.card_congr (nodeEquiv clauseCount width)]
  simp

abbrev GridNode (cnf : CNF) (width : Nat) := Node cnf.length width

/-- Residual-CNF state represented by the finite grid coordinates. -/
def residualAt (cnf : CNF) (i j : Nat) : CNF :=
  match cnf.drop i with
  | [] => []
  | clause :: rest => clause.drop j :: rest

def queryLiteral (cnf : CNF) {width : Nat} (s : GridNode cnf width) : Option Literal :=
  match s with
  | .grid i j =>
      match residualAt cnf i.val j.val with
      | (lit :: _) :: _ => some lit
      | _ => none
  | .poison => none
  | .ordinary => none

theorem queryLiteral_shape (cnf : CNF)
    (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1))
    (lit : Literal)
    (h : queryLiteral cnf (.grid i j) = some lit) :
    ∃ clause rest tail,
      cnf.drop i.val = clause :: rest ∧ clause.drop j.val = lit :: tail := by
  cases hdrop : cnf.drop i.val with
  | nil => simp [queryLiteral, residualAt, hdrop] at h
  | cons clause rest =>
      cases hclause : clause.drop j.val with
      | nil => simp [queryLiteral, residualAt, hdrop, hclause] at h
      | cons current tail =>
          simp [queryLiteral, residualAt, hdrop, hclause] at h
          subst current
          exact ⟨clause, rest, tail, rfl, hclause⟩
theorem queryLiteral_bounds (cnf : CNF)
    (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1))
    (lit : Literal)
    (h : queryLiteral cnf (.grid i j) = some lit) :
    i.val < cnf.length ∧ j.val < maxWidth cnf := by
  cases hd : cnf.drop i.val with
  | nil => simp [queryLiteral, residualAt, hd] at h
  | cons clause rest =>
      cases hc : clause.drop j.val with
      | nil => simp [queryLiteral, residualAt, hd, hc] at h
      | cons current tail =>
          simp [queryLiteral, residualAt, hd, hc] at h
          have hiPos : 0 < (cnf.drop i.val).length := by rw [hd]; simp
          have hi : i.val < cnf.length := by
            simpa [List.length_drop, Nat.sub_pos_iff_lt] using hiPos
          have hjPos : 0 < (clause.drop j.val).length := by rw [hc]; simp
          have hj : j.val < clause.length := by
            simpa [List.length_drop, Nat.sub_pos_iff_lt] using hjPos
          have hmem : clause ∈ cnf := head_drop_mem cnf i.val clause rest hd
          exact ⟨hi, lt_of_lt_of_le hj (clause_length_le_maxWidth cnf clause hmem)⟩

theorem residualAt_emptyClause_of_no_query (cnf : CNF)
    (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1))
    (hi : i.val < cnf.length)
    (hq : queryLiteral cnf (.grid i j) = none) :
    ∃ rest, residualAt cnf i.val j.val = [] :: rest := by
  have hdropNe : cnf.drop i.val ≠ [] := by
    intro hdrop
    have hlen : (cnf.drop i.val).length = 0 := by simp [hdrop]
    have hsub : cnf.length - i.val = 0 := by
      simpa [List.length_drop] using hlen
    have hle : cnf.length ≤ i.val := Nat.sub_eq_zero_iff_le.mp hsub
    exact (Nat.not_le_of_gt hi) hle
  cases hdrop : cnf.drop i.val with
  | nil => exact False.elim (hdropNe hdrop)
  | cons clause rest =>
      cases hclause : clause.drop j.val with
      | nil => exact ⟨rest, by simp [residualAt, hdrop, hclause]⟩
      | cons lit tail =>
          have : some lit = none := by
            simpa [queryLiteral, residualAt, hdrop, hclause] using hq
          cases this

def endpoint (cnf : CNF) {width : Nat} (s : GridNode cnf width) : Option Bool :=
  match s with
  | .grid i _ =>
      if i.val = cnf.length then some true
      else if (queryLiteral cnf s).isNone then some false else none
  | .poison => some true
  | .ordinary => some false

theorem residualAt_false_branch (cnf : CNF) (i j : Nat)
    (clause : List Literal) (rest : CNF)
    (hcur : cnf.drop i = clause :: rest) :
    residualAt cnf i (j + 1) = clause.drop (j + 1) :: rest := by
  simp [residualAt, hcur]

theorem residualAt_true_branch (cnf : CNF) (i : Nat)
    (clause : List Literal) (rest : CNF)
    (hcur : cnf.drop i = clause :: rest) :
    residualAt cnf (i + 1) 0 = rest := by
  have hnext : cnf.drop (i + 1) = rest := by
    calc
      cnf.drop (i + 1) = (cnf.drop i).drop 1 := by rw [← List.drop_drop]
      _ = rest := by rw [hcur]; rfl
  cases rest <;> simp [residualAt, hnext]

theorem queryLiteral_of_residual_head (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (lit : Literal) (tail : List Literal) (rest : CNF)
    (hres : residualAt cnf i.val j.val = (lit :: tail) :: rest) :
    queryLiteral cnf (.grid i j) = some lit := by
  simp [queryLiteral, hres]

def nextOnTrue (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (_j : Fin (width + 1))
    (hi : i.val < cnf.length) :
    Fin (cnf.length + 1) × Fin (width + 1) :=
  (⟨i.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hi)⟩,
    ⟨0, Nat.zero_lt_succ _⟩)

def nextOnFalse (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hj : j.val < width) : Fin (cnf.length + 1) × Fin (width + 1) :=
  (i, ⟨j.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hj)⟩)

theorem nextOnTrue_tracks_residual (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hi : i.val < cnf.length) (clause : List Literal) (rest : CNF)
    (hcur : cnf.drop i.val = clause :: rest) :
    residualAt cnf (nextOnTrue cnf width i j hi).1.val
      (nextOnTrue cnf width i j hi).2.val = rest := by
  simpa [nextOnTrue] using residualAt_true_branch cnf i.val clause rest hcur

theorem nextOnFalse_tracks_residual (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hj : j.val < width) (clause : List Literal) (rest : CNF)
    (lit : Literal) (tail : List Literal)
    (hcur : cnf.drop i.val = clause :: rest)
    (hclause : clause.drop j.val = lit :: tail) :
    residualAt cnf (nextOnFalse cnf width i j hj).1.val
      (nextOnFalse cnf width i j hj).2.val = tail :: rest := by
  have htail : clause.drop (j.val + 1) = tail := by
    calc
      clause.drop (j.val + 1) = (clause.drop j.val).drop 1 := by
        rw [← List.drop_drop]
      _ = tail := by rw [hclause]; rfl
  simpa [nextOnFalse] using
    (calc
      residualAt cnf i.val (j.val + 1) = clause.drop (j.val + 1) :: rest :=
        residualAt_false_branch cnf i.val j.val clause rest hcur
      _ = tail :: rest := by rw [htail])

def rank (cnf : CNF) (width : Nat) (s : GridNode cnf width) : Nat :=
  match s with
  | .grid i j => (cnf.length - i.val) * (width + 1) + (width - j.val)
  | .poison => 0
  | .ordinary => 0

theorem nextOnFalse_rank_lt (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hj : j.val < width) :
    rank cnf width (.grid (nextOnFalse cnf width i j hj).1
      (nextOnFalse cnf width i j hj).2) <
      rank cnf width (.grid i j) := by
  have hsub : width - (j.val + 1) < width - j.val := by
    rw [Nat.sub_succ]
    exact Nat.sub_lt (Nat.sub_pos_of_lt hj) Nat.zero_lt_one
  simpa [rank, nextOnFalse] using
    Nat.add_lt_add_left hsub ((cnf.length - i.val) * (width + 1))

theorem nextOnTrue_rank_lt (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hi : i.val < cnf.length) :
    rank cnf width (.grid (nextOnTrue cnf width i j hi).1
      (nextOnTrue cnf width i j hi).2) <
      rank cnf width (.grid i j) := by
  have hpos : 0 < cnf.length - i.val := Nat.sub_pos_of_lt hi
  have hA : cnf.length - (i.val + 1) + 1 = cnf.length - i.val := by
    rw [Nat.sub_succ]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos.ne')
  have hsmall : width < (width + 1) + (width - j.val) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  calc
    rank cnf width (.grid (nextOnTrue cnf width i j hi).1
      (nextOnTrue cnf width i j hi).2) =
        (cnf.length - (i.val + 1)) * (width + 1) + width := by
          simp [rank, nextOnTrue]
    _ < (cnf.length - (i.val + 1)) * (width + 1) +
        ((width + 1) + (width - j.val)) :=
          Nat.add_lt_add_left hsmall _
    _ = (cnf.length - i.val) * (width + 1) + (width - j.val) := by
          rw [← hA, Nat.add_mul]
          simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = rank cnf width (.grid i j) := by simp [rank]

def nextState (a : Nat → Bool) (cnf : CNF)
    (s : GridNode cnf (maxWidth cnf)) : Option (GridNode cnf (maxWidth cnf)) :=
  match s with
  | .grid i j =>
      if hi : i.val < cnf.length then
        if hj : j.val < maxWidth cnf then
          match queryLiteral cnf (.grid i j) with
          | none => none
          | some lit =>
              if h : a lit.1 == lit.2 then
                some (.grid (nextOnTrue cnf (maxWidth cnf) i j hi).1
                  (nextOnTrue cnf (maxWidth cnf) i j hi).2)
              else
                some (.grid (nextOnFalse cnf (maxWidth cnf) i j hj).1
                  (nextOnFalse cnf (maxWidth cnf) i j hj).2)
        else none
      else none
  | .poison => none
  | .ordinary => none

def terminalNode (cnf : CNF) (s : GridNode cnf (maxWidth cnf)) :
    Node cnf.length (maxWidth cnf) :=
  match s with
  | .grid i _ => if i.val = cnf.length then .poison else .ordinary
  | .poison => .poison
  | .ordinary => .ordinary

def residualNode (cnf : CNF) (s : GridNode cnf (maxWidth cnf)) : CNF :=
  match s with
  | .grid i j => residualAt cnf i.val j.val
  | .poison => []
  | .ordinary => [[]]

inductive GridRun (a : Nat → Bool) (cnf : CNF) :
    GridNode cnf (maxWidth cnf) → List (Nat × Bool) →
    Node cnf.length (maxWidth cnf) → Prop
  | stop (s : GridNode cnf (maxWidth cnf))
      (h : nextState a cnf s = none) :
      GridRun a cnf s [] (terminalNode cnf s)
  | step (s s' : GridNode cnf (maxWidth cnf)) (lit : Literal)
      (trace : List (Nat × Bool)) (dest : Node cnf.length (maxWidth cnf))
      (hq : queryLiteral cnf s = some lit)
      (hn : nextState a cnf s = some s')
      (hr : GridRun a cnf s' trace dest) :
      GridRun a cnf s ((lit.1, a lit.1) :: trace) dest

theorem nextState_rank_lt (a : Nat → Bool) (cnf : CNF)
    (s s' : GridNode cnf (maxWidth cnf))
    (h : nextState a cnf s = some s') :
    rank cnf (maxWidth cnf) s' < rank cnf (maxWidth cnf) s := by
  cases s with
  | poison => simp [nextState] at h
  | ordinary => simp [nextState] at h
  | grid i j =>
      by_cases hi : i.val < cnf.length
      · by_cases hj : j.val < maxWidth cnf
        · cases hq : queryLiteral cnf (.grid i j) with
          | none => simp [nextState, hi, hj, hq] at h
          | some lit =>
              by_cases heq : a lit.1 == lit.2
              · simp [nextState, hi, hj, hq, heq] at h
                cases h
                exact nextOnTrue_rank_lt cnf (maxWidth cnf) i j hi
              · simp [nextState, hi, hj, hq, heq] at h
                cases h
                exact nextOnFalse_rank_lt cnf (maxWidth cnf) i j hj
        · simp [nextState, hi, hj] at h
      · simp [nextState, hi] at h

 theorem gridRun_terminates (a : Nat → Bool) (cnf : CNF)
    (s : GridNode cnf (maxWidth cnf)) :
    ∃ trace dest, GridRun a cnf s trace dest := by
  induction h : rank cnf (maxWidth cnf) s using Nat.strong_induction_on generalizing s with
  | h n ih =>
      cases s with
      | poison => exact ⟨[], .poison, .stop _ (by simp [nextState])⟩
      | ordinary => exact ⟨[], .ordinary, .stop _ (by simp [nextState])⟩
      | grid i j =>
          cases hq : queryLiteral cnf (.grid i j) with
          | none => exact ⟨[], terminalNode cnf (.grid i j), .stop _ (by simp [nextState, hq])⟩
          | some lit =>
              have hb := queryLiteral_bounds cnf i j lit hq
              have hnext : nextState a cnf (.grid i j) ≠ none := by
                simp only [nextState, hb.1, hb.2, hq]
                by_cases hcond : a lit.1 == lit.2 <;> simp [hcond]
              obtain ⟨s', hs'⟩ : ∃ s', nextState a cnf (.grid i j) = some s' := by
                cases heq : nextState a cnf (.grid i j) with
                | none => exact False.elim (hnext heq)
                | some s' => exact ⟨s', rfl⟩
              have hlt := nextState_rank_lt a cnf (.grid i j) s' hs'
              have hltN : rank cnf (maxWidth cnf) s' < n := by
                rw [← h]
                exact hlt
              obtain ⟨trace, dest, hrun⟩ :=
                ih (rank cnf (maxWidth cnf) s') hltN s' rfl
              exact ⟨(lit.1, a lit.1) :: trace, dest,
                .step (.grid i j) s' lit trace dest hq hs' hrun⟩

#print axioms node_card
theorem gridRun_poison_iff_cnf_satisfied
    (a : Nat → Bool) (cnf : CNF)
    (s : GridNode cnf (maxWidth cnf)) (trace : List (Nat × Bool))
    (dest : Node cnf.length (maxWidth cnf))
    (hRun : GridRun a cnf s trace dest) :
    dest = .poison ↔ cnfSatisfied a (residualNode cnf s) = true := by
  induction hRun with
  | stop s hnext =>
      cases s with
      | poison => simp [terminalNode, residualNode, cnfSatisfied]
      | ordinary => simp [terminalNode, residualNode, cnfSatisfied, clauseSatisfied]
      | grid i j =>
          by_cases hiEq : i.val = cnf.length
          · simp [terminalNode, residualNode, residualAt, hiEq, cnfSatisfied]
          · have hi : i.val < cnf.length := by
              have hle : i.val ≤ cnf.length := Nat.le_of_lt_succ i.isLt
              exact lt_of_le_of_ne hle hiEq
            have hq : queryLiteral cnf (.grid i j) = none := by
              cases hquery : queryLiteral cnf (.grid i j) with
              | none => rfl
              | some lit =>
                  have hb := queryLiteral_bounds cnf i j lit hquery
                  by_cases heq : a lit.1 == lit.2
                  · simp [nextState, hb.1, hb.2, hquery, heq] at hnext
                  · simp [nextState, hb.1, hb.2, hquery, heq] at hnext
            obtain ⟨rest, hempty⟩ :=
              residualAt_emptyClause_of_no_query cnf i j hi hq
            simp [terminalNode, residualNode, hiEq, hempty,
              cnfSatisfied, clauseSatisfied]
  | step s s' lit trace dest hq hn hchild ih =>
      cases s with
      | poison => simp [queryLiteral] at hq
      | ordinary => simp [queryLiteral] at hq
      | grid i j =>
          obtain ⟨clause, rest, tail, hcur, hclause⟩ :=
            queryLiteral_shape cnf i j lit hq
          have hb := queryLiteral_bounds cnf i j lit hq
          have hparent : residualAt cnf i.val j.val = (lit :: tail) :: rest := by
            simp [residualAt, hcur, hclause]
          by_cases heq : a lit.1 == lit.2
          · have hs : s' = .grid (nextOnTrue cnf (maxWidth cnf) i j hb.1).1
                (nextOnTrue cnf (maxWidth cnf) i j hb.1).2 := by
              apply Option.some.inj
              simpa [nextState, hb.1, hb.2, hq, heq] using hn.symm
            have hres : residualNode cnf s' = rest := by
              rw [hs]
              simpa [residualNode] using
                nextOnTrue_tracks_residual cnf (maxWidth cnf) i j hb.1
                  clause rest hcur
            have ih' : dest = .poison ↔ cnfSatisfied a rest = true := by
              simpa [hres] using ih
            simpa [residualNode, hparent, cnfSatisfied, clauseSatisfied,
              literalSatisfied, heq] using ih'
          · have hs : s' = .grid (nextOnFalse cnf (maxWidth cnf) i j hb.2).1
                (nextOnFalse cnf (maxWidth cnf) i j hb.2).2 := by
              apply Option.some.inj
              simpa [nextState, hb.1, hb.2, hq, heq] using hn.symm
            have hres : residualNode cnf s' = tail :: rest := by
              rw [hs]
              simpa [residualNode] using
                nextOnFalse_tracks_residual cnf (maxWidth cnf) i j hb.2
                  clause rest lit tail hcur hclause
            have ih' : dest = .poison ↔ cnfSatisfied a (tail :: rest) = true := by
              simpa [hres] using ih
            simpa [residualNode, hparent, cnfSatisfied, clauseSatisfied,
              literalSatisfied, heq] using ih'

theorem initialGrid_poison_iff_cnf_satisfied (a : Nat → Bool) (cnf : CNF) :
    (∃ trace, GridRun a cnf (.grid 0 0) trace .poison) ↔
      cnfSatisfied a cnf = true := by
  have hroot : residualNode cnf (.grid 0 0) = cnf := by
    cases cnf <;> rfl
  constructor
  · rintro ⟨trace, hrun⟩
    have h := gridRun_poison_iff_cnf_satisfied a cnf (.grid 0 0) trace .poison hrun
    simpa [hroot] using h.mp rfl
  · intro hsat
    obtain ⟨trace, dest, hrun⟩ :=
      gridRun_terminates a cnf (.grid 0 0)
    have h := gridRun_poison_iff_cnf_satisfied a cnf (.grid 0 0) trace dest hrun
    have hdest : dest = .poison := h.mpr (by simpa [hroot] using hsat)
    subst dest
    exact ⟨trace, hrun⟩

#print axioms node_card
#print axioms residualAt_true_branch
#print axioms queryLiteral_of_residual_head
#print axioms nextOnTrue_tracks_residual
#print axioms nextOnFalse_tracks_residual
#print axioms nextOnFalse_rank_lt
#print axioms nextOnTrue_rank_lt
#print axioms nextState_rank_lt
#print axioms gridRun_terminates
#print axioms gridRun_poison_iff_cnf_satisfied
#print axioms initialGrid_poison_iff_cnf_satisfied

end QueryDAG.FiniteGridChecker


namespace QueryDAG.ExplicitReductionDAG

open QueryDAG.FiniteGridChecker
def Conflict (trace : List (Nat × Bool)) (v : Nat) : Prop :=
  (v, false) ∈ trace ∧ (v, true) ∈ trace

noncomputable def traceAssignment (trace : List (Nat × Bool)) (v : Nat) : Bool :=
  if h : ∃ b, (v, b) ∈ trace then Classical.choose h else false

theorem noConflict_coherentOn (selected : Finset Nat)
    (trace : List (Nat × Bool))
    (hNoConflict : ∀ v, v ∈ selected → ¬ Conflict trace v) :
    ∀ v, v ∈ selected → ∀ b₁ b₂,
      (v, b₁) ∈ trace → (v, b₂) ∈ trace → b₁ = b₂ := by
  intro v hv b₁ b₂ h₁ h₂
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (hNoConflict v hv ⟨h₁, h₂⟩)
  · exact False.elim (hNoConflict v hv ⟨h₂, h₁⟩)
  · rfl

theorem traceAssignment_agrees (selected : Finset Nat)
    (trace : List (Nat × Bool))
    (hNoConflict : ∀ v, v ∈ selected → ¬ Conflict trace v)
    (v : Nat) (hv : v ∈ selected) (b : Bool) (hmem : (v, b) ∈ trace) :
    traceAssignment trace v = b := by
  have hex : ∃ c, (v, c) ∈ trace := ⟨b, hmem⟩
  rw [traceAssignment, dif_pos hex]
  have hchosen : (v, Classical.choose hex) ∈ trace := Classical.choose_spec hex
  exact (noConflict_coherentOn selected trace hNoConflict v hv
    (Classical.choose hex) b hchosen hmem)

/-- Node constructors for the glued reduction graph. The selectors choose a
forced singleton branch, a forced marker-pair branch, or the main checker.
Every wrong force answer goes to the one-query ordinary exit. -/
inductive Node (cnf : CNF) (w x : Nat) where
  | selectW (i : Fin w)
  | selectPair (i : Fin x)
  | forceFirst (i : Fin w)
  | forceSecond (i : Fin w)
  | pairFirstZero (i : Fin x)
  | pairSecondZero (i : Fin x)
  | pairFirstOne (i : Fin x)
  | pairSecondOne (i : Fin x)
  | mainX (i : Fin x)
  | mainMarkerFirst (i : Fin x) (b : Bool)
  | mainMarkerSecond (i : Fin x) (b : Bool)
  | grid (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1))
  | exitZ
  | ordinaryPositive
  | ordinaryNegative
  | poison
  deriving DecidableEq, Repr

abbrev Graph (cnf : CNF) (w x : Nat) := Node cnf w x

abbrev Code (cnf : CNF) (w x : Nat) :=
  Sum (Fin w) (Sum (Fin x) (Sum (Fin w × Bool)
    (Sum (Fin x × Fin 4) (Sum (Fin x)
      (Sum (Fin x × Bool × Bool)
        (Sum (Fin (cnf.length + 1) × Fin (maxWidth cnf + 1)) (Fin 4)))))))

def terminalCode (cnf : CNF) (w x : Nat) (k : Fin 4) : Code cnf w x :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr k))))))

def encode (cnf : CNF) (w x : Nat) : Graph cnf w x → Code cnf w x
  | .selectW i => Sum.inl i
  | .selectPair i => Sum.inr (Sum.inl i)
  | .forceFirst i => Sum.inr (Sum.inr (Sum.inl (i, false)))
  | .forceSecond i => Sum.inr (Sum.inr (Sum.inl (i, true)))
  | .pairFirstZero i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 0))))
  | .pairSecondZero i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 1))))
  | .pairFirstOne i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 2))))
  | .pairSecondOne i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, 3))))
  | .mainX i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  | .mainMarkerFirst i b =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, false, b))))))
  | .mainMarkerSecond i b =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, true, b))))))
  | .grid i j =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (i, j)))))))
  | .exitZ => terminalCode cnf w x 0
  | .ordinaryPositive => terminalCode cnf w x 1
  | .ordinaryNegative => terminalCode cnf w x 2
  | .poison => terminalCode cnf w x 3

theorem encode_injective (cnf : CNF) (w x : Nat) :
    Function.Injective (encode cnf w x) := by
  intro a b h
  cases a <;> cases b <;> simp [encode] at h <;> cases h <;> simp_all
instance (cnf : CNF) (w x : Nat) : Finite (Graph cnf w x) :=
  Finite.of_injective (encode cnf w x) (encode_injective cnf w x)

noncomputable instance (cnf : CNF) (w x : Nat) : Fintype (Graph cnf w x) :=
  Fintype.ofFinite _

def markerZero (w i : Nat) : Nat := w + 2 * i
def markerOne (w i : Nat) : Nat := w + 2 * i + 1
def selectorWVar (w x i : Nat) : Nat := w + 2 * x + i
def selectorPairVar (w x i : Nat) : Nat := w + 2 * x + w + i
def exitVar (w x : Nat) : Nat := w + 2 * x + w + x

/-- Query labels of all nonterminal nodes. In particular, the one shared
ordinary exit queries fresh `z` only once. -/
def query (cnf : CNF) (w x : Nat) : Graph cnf w x → Option Nat
  | .selectW i => some (selectorWVar w x i.val)
  | .selectPair i => some (selectorPairVar w x i.val)
  | .forceFirst i | .forceSecond i => some i.val
  | .pairFirstZero i | .pairSecondZero i => some (markerZero w i.val)
  | .pairFirstOne i | .pairSecondOne i => some (markerOne w i.val)
  | .mainX i => some i.val
  | .mainMarkerFirst i b | .mainMarkerSecond i b =>
      some (if b then markerOne w i.val else markerZero w i.val)
  | .grid i j => (queryLiteral cnf (.grid i j) : Option Literal).map Prod.fst
  | .exitZ => some (exitVar w x)
  | .ordinaryPositive | .ordinaryNegative | .poison => none

/-- Binary transition function. The `w>0,x>0` premises allow selectors to
advance to their next indexed stage; the reduction pads x to be nonempty. -/
def next (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    Graph cnf w x → Bool → Graph cnf w x
  | .selectW i, b =>
      if b then
        if h : i.val + 1 < w then .selectW ⟨i.val + 1, h⟩
        else .selectPair ⟨0, hx⟩
      else .forceFirst i
  | .selectPair i, b =>
      if b then
        if h : i.val + 1 < x then .selectPair ⟨i.val + 1, h⟩
        else .mainX ⟨0, hx⟩
      else .pairFirstZero i
  | .forceFirst i, b => if b then .exitZ else .forceSecond i
  | .forceSecond i, b => if b then .poison else .exitZ
  | .pairFirstZero i, b => if b then .exitZ else .pairSecondZero i
  | .pairSecondZero i, b => if b then .pairFirstOne i else .exitZ
  | .pairFirstOne i, b => if b then .exitZ else .pairSecondOne i
  | .pairSecondOne i, b => if b then .poison else .exitZ
  | .mainX i, b => .mainMarkerFirst i b
  | .mainMarkerFirst i b, answer =>
      if answer then .exitZ else .mainMarkerSecond i b
  | .mainMarkerSecond i b, answer =>
      if answer then
        if h : i.val + 1 < x then .mainX ⟨i.val + 1, h⟩
        else .grid ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩
      else .exitZ
  | .grid i j, answer =>
      if hi : i.val < cnf.length then
        if hj : j.val < maxWidth cnf then
          match queryLiteral cnf (.grid i j) with
          | none => .exitZ
          | some lit =>
              if answer == lit.2 then
                let t := nextOnTrue cnf (maxWidth cnf) i j hi
                .grid t.1 t.2
              else
                let f := nextOnFalse cnf (maxWidth cnf) i j hj
                .grid f.1 f.2
        else .exitZ
      else .poison
  | .exitZ, b => if b then .ordinaryNegative else .ordinaryPositive
  | .ordinaryPositive, _ => .ordinaryPositive
  | .ordinaryNegative, _ => .ordinaryNegative
  | .poison, _ => .poison

def gridProjection (cnf : CNF) (w x : Nat) :
    Graph cnf w x → Option (GridNode cnf (maxWidth cnf))
  | .grid i j => some (.grid i j)
  | .selectW _ | .selectPair _ | .forceFirst _ | .forceSecond _
  | .pairFirstZero _ | .pairSecondZero _ | .pairFirstOne _ | .pairSecondOne _
  | .mainX _ | .mainMarkerFirst _ _ | .mainMarkerSecond _ _
  | .exitZ | .ordinaryPositive | .ordinaryNegative | .poison => none

def checkerNode (cnf : CNF) (w x : Nat) :
    Graph cnf w x → QueryDAG.FiniteGridChecker.Node cnf.length (maxWidth cnf)
  | .grid i j => .grid i j
  | .poison => .poison
  | _ => .ordinary

def terminalTarget (cnf : CNF) (w x : Nat) : Graph cnf w x → Graph cnf w x
  | .grid i _ => if i.val = cnf.length then .poison else .exitZ
  | .ordinaryPositive => .ordinaryPositive
  | .ordinaryNegative => .ordinaryNegative
  | .poison => .poison
  | _ => .exitZ

inductive Run (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    Graph cnf w x → List (Nat × Bool) → Graph cnf w x → Prop
  | stop (n : Graph cnf w x) (hq : query cnf w x n = none) :
      Run cnf w x hw hx n [] (terminalTarget cnf w x n)
  | step (n : Graph cnf w x) (v : Nat) (b : Bool)
      (n' dest : Graph cnf w x) (rest : List (Nat × Bool))
      (hq : query cnf w x n = some v)
      (hn : next cnf w x hw hx n b = n')
      (hr : Run cnf w x hw hx n' rest dest) :
      Run cnf w x hw hx n ((v, b) :: rest) dest

theorem no_poison_from_ordinaryPositive (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx .ordinaryPositive trace .poison) : False := by
  cases h with
  | step n v b n' dest rest hq hn hr => simp [query] at hq

theorem no_poison_from_ordinaryNegative (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx .ordinaryNegative trace .poison) : False := by
  cases h with
  | step n v b n' dest rest hq hn hr => simp [query] at hq

theorem no_poison_from_exitZ (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx .exitZ trace .poison) : False := by
  cases h with
  | step n v b n' dest rest hq hn hr =>
      simp [query] at hq
      subst v
      cases b
      · simp [next] at hn
        subst n'
        exact no_poison_from_ordinaryPositive cnf w x hw hx rest hr
      · simp [next] at hn
        subst n'
        exact no_poison_from_ordinaryNegative cnf w x hw hx rest hr

theorem mainX_poison_reaches_later_stage (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i j : Fin x) (hij : i.val ≤ j.val)
    (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.mainX i) trace .poison) :
    ∃ tracePrefix tail, trace = tracePrefix ++ tail ∧
      Run cnf w x hw hx (.mainX j) tail .poison := by
  induction h : x - i.val using Nat.strong_induction_on generalizing i j trace with
  | h n ih =>
      by_cases heq : i.val = j.val
      · have hijEq : i = j := Fin.ext heq
        subst j
        exact ⟨[], trace, by simp, hRun⟩
      · have hijLt : i.val < j.val := Nat.lt_of_le_of_ne hij heq
        cases hRun with
        | step n v b n' dest rest hq hn hr =>
            simp [query] at hq
            subst v
            simp [next] at hn
            subst n'
            cases hr with
            | step n v firstAnswer n' dest rest₁ hq₁ hn₁ hr₁ =>
                simp [query] at hq₁
                subst v
                cases firstAnswer
                · simp [next] at hn₁
                  subst n'
                  cases hr₁ with
                  | step n v secondAnswer n' dest rest₂ hq₂ hn₂ hr₂ =>
                      simp [query] at hq₂
                      subst v
                      cases secondAnswer
                      · simp [next] at hn₂
                        subst n'
                        exact False.elim
                          (no_poison_from_exitZ cnf w x hw hx rest₂ hr₂)
                      · have hnextlt : i.val + 1 < x := by omega
                        simp [next, hnextlt] at hn₂
                        subst n'
                        let i' : Fin x := ⟨i.val + 1, hnextlt⟩
                        have hnextLe : i'.val ≤ j.val := by
                          simp [i']
                          exact Nat.succ_le_of_lt hijLt
                        have hsub : x - (i.val + 1) < x - i.val := by
                          rw [Nat.sub_succ]
                          exact Nat.sub_lt (Nat.sub_pos_of_lt i.isLt) Nat.zero_lt_one
                        have hltN : x - (i.val + 1) < n := by
                          rw [← h]
                          exact hsub
                        obtain ⟨pre, tail, htrace, hpath⟩ :=
                          ih (x - (i.val + 1)) hltN i' j hnextLe rest₂ hr₂ rfl
                        refine ⟨[(i.val, b),
                          ((if b then markerOne w i.val else markerZero w i.val), false),
                          ((if b then markerOne w i.val else markerZero w i.val), true)]
                          ++ pre, tail, ?_, hpath⟩
                        simp [htrace]
                · simp [next] at hn₁
                  subst n'
                  exact False.elim
                    (no_poison_from_exitZ cnf w x hw hx rest₁ hr₁)

theorem mainX_poison_reaches_grid (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.mainX i) trace .poison) :
    ∃ tracePrefix tail,
      trace = tracePrefix ++ tail ∧
      Run cnf w x hw hx (.grid ⟨0, Nat.succ_pos _⟩
        ⟨0, Nat.succ_pos _⟩) tail .poison := by
  induction h : x - i.val using Nat.strong_induction_on generalizing i trace with
  | h n ih =>
      cases hRun with
      | step n v b n' dest rest hq hn hr =>
          simp [query] at hq
          subst v
          simp [next] at hn
          subst n'
          cases hr with
          | step n v c n' dest rest₁ hq₁ hn₁ hr₁ =>
              simp [query] at hq₁
              subst v
              cases c
              · simp [next] at hn₁
                subst n'
                cases hr₁ with
                | step n v d n' dest rest₂ hq₂ hn₂ hr₂ =>
                    simp [query] at hq₂
                    subst v
                    cases d
                    · simp [next] at hn₂
                      subst n'
                      exact False.elim (no_poison_from_exitZ cnf w x hw hx rest₂ hr₂)
                    · by_cases hlt : i.val + 1 < x
                      · simp [next, hlt] at hn₂
                        subst n'
                        have hsub : x - (i.val + 1) < x - i.val := by
                          rw [Nat.sub_succ]
                          exact Nat.sub_lt (Nat.sub_pos_of_lt i.isLt) Nat.zero_lt_one
                        have hltN : x - (i.val + 1) < n := by
                          rw [← h]
                          exact hsub
                        obtain ⟨tracePrefix, tail, htrace, hpath⟩ :=
                          ih (x - (i.val + 1)) hltN ⟨i.val + 1, hlt⟩
                            rest₂ hr₂ rfl
                        refine ⟨[(i.val, b),
                          ((if b then markerOne w i.val else markerZero w i.val), false),
                          ((if b then markerOne w i.val else markerZero w i.val), true)]
                          ++ tracePrefix, tail, ?_, hpath⟩
                        simp [htrace]
                      · simp [next, hlt] at hn₂
                        subst n'
                        exact ⟨[(i.val, b),
                          ((if b then markerOne w i.val else markerZero w i.val), false),
                          ((if b then markerOne w i.val else markerZero w i.val), true)],
                          rest₂, by simp, hr₂⟩
              · simp [next] at hn₁
                subst n'
                exact False.elim (no_poison_from_exitZ cnf w x hw hx rest₁ hr₁)


theorem mainX_poison_forces_its_marker_conflict (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.mainX i) trace .poison) :
    ∃ b, (i.val, b) ∈ trace ∧
      Conflict trace (if b then markerOne w i.val else markerZero w i.val) := by
  cases hRun with
  | step n v b n' dest rest hq hn hr =>
      simp [query] at hq
      subst v
      simp [next] at hn
      subst n'
      cases hr with
      | step n v firstAnswer n' dest rest₁ hq₁ hn₁ hr₁ =>
          simp [query] at hq₁
          subst v
          cases firstAnswer
          · simp [next] at hn₁
            subst n'
            cases hr₁ with
            | step n v secondAnswer n' dest rest₂ hq₂ hn₂ hr₂ =>
                simp [query] at hq₂
                subst v
                cases secondAnswer
                · simp [next] at hn₂
                  subst n'
                  exact False.elim (no_poison_from_exitZ cnf w x hw hx rest₂ hr₂)
                · simp [next] at hn₂
                  subst n'
                  refine ⟨b, ?_, ?_⟩ <;> simp [Conflict]
          · simp [next] at hn₁
            subst n'
            exact False.elim (no_poison_from_exitZ cnf w x hw hx rest₁ hr₁)


theorem graphGridRun_of_run (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (a : Nat → Bool)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w)
    (n dest : Graph cnf w x) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx n trace dest) :
    ∀ s, gridProjection cnf w x n = some s →
      (∀ v b, (v, b) ∈ trace → v < w → a v = b) →
      GridRun a cnf s trace (checkerNode cnf w x dest) := by
  induction hRun with
  | stop n hq =>
      intro s hproj hagree
      cases n with
      | grid i j =>
          simp [gridProjection] at hproj
          cases hproj
          have hqNone : queryLiteral cnf (.grid i j) = none := by
            cases hquery : queryLiteral cnf (.grid i j) with
            | none => rfl
            | some lit => simp [query, hquery] at hq
          have hgridEnd : checkerNode cnf w x
              (terminalTarget cnf w x (.grid i j)) =
              terminalNode cnf (.grid i j) := by
            by_cases hi : i.val = cnf.length <;>
              simp [checkerNode, terminalTarget, terminalNode, hi]
          rw [hgridEnd]
          exact GridRun.stop _ (by simp [nextState, hqNone])
      | selectW _ | selectPair _ | forceFirst _ | forceSecond _
      | pairFirstZero _ | pairSecondZero _ | pairFirstOne _ | pairSecondOne _
      | mainX _ | mainMarkerFirst _ _ | mainMarkerSecond _ _
      | exitZ | ordinaryPositive | ordinaryNegative | poison =>
          simp [gridProjection] at hproj
  | step n v b n' dest rest hq hn hr ih =>
      intro s hproj hagree
      cases n with
      | grid i j =>
          cases hquery : queryLiteral cnf (.grid i j) with
          | none => simp [query, hquery] at hq
          | some lit =>
              have hv : v = lit.1 := by
                have heq : lit.1 = v := Option.some.inj (by simpa [query, hquery] using hq)
                exact heq.symm
              subst v
              simp [gridProjection] at hproj
              cases hproj
              obtain ⟨clause, clauses, tail, hcur, hclause⟩ :=
                queryLiteral_shape cnf i j lit hquery
              have hclauseMem : clause ∈ cnf :=
                head_drop_mem cnf i.val clause clauses hcur
              have hlitMem : lit ∈ clause :=
                head_drop_mem clause j.val lit tail hclause
              have hvar := hvars clause hclauseMem lit hlitMem
              have ha : a lit.1 = b := hagree lit.1 b (by simp) hvar
              have hb := queryLiteral_bounds cnf i j lit hquery
              have htailAgree : ∀ v b, (v, b) ∈ rest → v < w → a v = b := by
                intro u value hu huv
                exact hagree u value (List.mem_cons_of_mem _ hu) huv
              by_cases hbit : b == lit.2
              · have hnext : next cnf w x hw hx (.grid i j) b =
                    .grid (nextOnTrue cnf (maxWidth cnf) i j hb.1).1
                      (nextOnTrue cnf (maxWidth cnf) i j hb.1).2 := by
                  simp [next, hb.1, hb.2, hquery, hbit]
                rw [hnext] at hn
                subst n'
                have haeq : a lit.1 == lit.2 := by rw [ha]; exact hbit
                have hstate : nextState a cnf (.grid i j) =
                    some (.grid (nextOnTrue cnf (maxWidth cnf) i j hb.1).1
                      (nextOnTrue cnf (maxWidth cnf) i j hb.1).2) := by
                  simp [nextState, hb.1, hb.2, hquery, haeq]
                have hchild := ih _ rfl htailAgree
                simpa [ha] using GridRun.step (.grid i j)
                  (.grid (nextOnTrue cnf (maxWidth cnf) i j hb.1).1
                    (nextOnTrue cnf (maxWidth cnf) i j hb.1).2)
                  lit rest (checkerNode cnf w x dest) hquery hstate hchild
              · have hnext : next cnf w x hw hx (.grid i j) b =
                    .grid (nextOnFalse cnf (maxWidth cnf) i j hb.2).1
                      (nextOnFalse cnf (maxWidth cnf) i j hb.2).2 := by
                  simp [next, hb.1, hb.2, hquery, hbit]
                rw [hnext] at hn
                subst n'
                have haeq : ¬(a lit.1 == lit.2) := by
                  rw [ha]
                  exact hbit
                have hstate : nextState a cnf (.grid i j) =
                    some (.grid (nextOnFalse cnf (maxWidth cnf) i j hb.2).1
                      (nextOnFalse cnf (maxWidth cnf) i j hb.2).2) := by
                  simp [nextState, hb.1, hb.2, hquery, haeq]
                have hchild := ih _ rfl htailAgree
                simpa [ha] using GridRun.step (.grid i j)
                  (.grid (nextOnFalse cnf (maxWidth cnf) i j hb.2).1
                    (nextOnFalse cnf (maxWidth cnf) i j hb.2).2)
                  lit rest (checkerNode cnf w x dest) hquery hstate hchild
      | selectW _ | selectPair _ | forceFirst _ | forceSecond _
      | pairFirstZero _ | pairSecondZero _ | pairFirstOne _ | pairSecondOne _
      | mainX _ | mainMarkerFirst _ _ | mainMarkerSecond _ _
      | exitZ | ordinaryPositive | ordinaryNegative | poison =>
          simp [gridProjection] at hproj

theorem gridBranch_poison_implies_satisfiable
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (a : Nat → Bool)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w)
    (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.grid ⟨0, Nat.succ_pos _⟩
      ⟨0, Nat.succ_pos _⟩) trace .poison)
    (hAgree : ∀ v b, (v, b) ∈ trace → v < w → a v = b) :
    cnfSatisfied a cnf = true := by
  have hgrid := graphGridRun_of_run cnf w x hw hx a hvars
    (.grid ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩) .poison trace hRun
    (.grid ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩) rfl hAgree
  have hgrid' : GridRun a cnf (.grid 0 0) trace .poison := by
    simpa [checkerNode] using hgrid
  exact (initialGrid_poison_iff_cnf_satisfied a cnf).mp ⟨trace, hgrid'⟩

theorem mainX_marker_membership_forces_opposite_value
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (selected : Finset Nat) (i : Fin x) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.mainX i) trace .poison)
    (hNoConflict : ∀ v, v ∈ selected → ¬ Conflict trace v)
    (hMarkerHit : markerZero w i.val ∈ selected ∨ markerOne w i.val ∈ selected) :
    ∃ b, (i.val, b) ∈ trace ∧
      (if b then markerOne w i.val else markerZero w i.val) ∉ selected ∧
      (if b then markerZero w i.val else markerOne w i.val) ∈ selected := by
  obtain ⟨b, hxb, hconflict⟩ :=
    mainX_poison_forces_its_marker_conflict cnf w x hw hx i trace hRun
  have hblocked : (if b then markerOne w i.val else markerZero w i.val) ∉ selected := by
    intro hmem
    exact hNoConflict _ hmem hconflict
  cases b
  · rcases hMarkerHit with hzero | hone
    · exact False.elim (hblocked hzero)
    · exact ⟨false, hxb, hblocked, hone⟩
  · rcases hMarkerHit with hzero | hone
    · exact ⟨true, hxb, hblocked, hzero⟩
    · exact False.elim (hblocked hone)


theorem mainPath_poison_observes_each_existential
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.mainX ⟨0, hx⟩) trace .poison) :
    ∀ i : Fin x, ∃ b, (i.val, b) ∈ trace := by
  intro i
  obtain ⟨pre, tail, htrace, hstage⟩ :=
    mainX_poison_reaches_later_stage cnf w x hw hx ⟨0, hx⟩ i
      (Nat.zero_le _) trace hRun
  obtain ⟨b, hmem, _⟩ :=
    mainX_poison_forces_its_marker_conflict cnf w x hw hx i tail hstage
  exact ⟨b, by rw [htrace]; exact List.mem_append.mpr (Or.inr hmem)⟩

theorem mainPath_x_matches_single_selected_marker
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (selected : Finset Nat) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.mainX ⟨0, hx⟩) trace .poison)
    (hNoConflict : ∀ v, v ∈ selected → ¬ Conflict trace v)
    (hXvars : ∀ i : Fin x, i.val < w)
    (hW : ∀ v, v < w → v ∈ selected)
    (hMarkerHit : ∀ i : Fin x,
      markerZero w i.val ∈ selected ∨ markerOne w i.val ∈ selected) :
    ∀ i : Fin x,
      (traceAssignment trace i.val = false ∧ markerOne w i.val ∈ selected) ∨
      (traceAssignment trace i.val = true ∧ markerZero w i.val ∈ selected) := by
  intro i
  obtain ⟨pre, tail, htrace, hstage⟩ :=
    mainX_poison_reaches_later_stage cnf w x hw hx ⟨0, hx⟩ i
      (Nat.zero_le _) trace hRun
  have hNoConflictTail : ∀ v, v ∈ selected → ¬ Conflict tail v := by
    intro v hv ⟨hf, ht⟩
    apply hNoConflict v hv
    constructor
    · rw [htrace]
      exact List.mem_append.mpr (Or.inr hf)
    · rw [htrace]
      exact List.mem_append.mpr (Or.inr ht)
  obtain ⟨b, hxb, hblocked, hselected⟩ :=
    mainX_marker_membership_forces_opposite_value cnf w x hw hx selected
      i tail hstage hNoConflictTail (hMarkerHit i)
  have hfull : (i.val, b) ∈ trace := by
    rw [htrace]
    exact List.mem_append.mpr (Or.inr hxb)
  have hassign := traceAssignment_agrees selected trace hNoConflict
    i.val (hW i.val (hXvars i)) b hfull
  cases b
  · exact Or.inl ⟨hassign, hselected⟩
  · exact Or.inr ⟨hassign, hselected⟩


theorem mainPoison_satisfiable_from_consistent_trace
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (selected : Finset Nat) (trace : List (Nat × Bool))
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w)
    (hRun : Run cnf w x hw hx (.mainX ⟨0, hx⟩) trace .poison)
    (hNoConflict : ∀ v, v ∈ selected → ¬ Conflict trace v)
    (hW : ∀ v, v < w → v ∈ selected) :
    cnfSatisfied (traceAssignment trace) cnf = true ∧
      ∀ v b, (v, b) ∈ trace → v < w → traceAssignment trace v = b := by
  obtain ⟨tracePrefix, tail, htrace, hgrid⟩ :=
    mainX_poison_reaches_grid cnf w x hw hx ⟨0, hx⟩ trace hRun
  have hAgreeTail : ∀ v b, (v, b) ∈ tail → v < w →
      traceAssignment trace v = b := by
    intro v b hmem hv
    apply traceAssignment_agrees selected trace hNoConflict v (hW v hv) b
    rw [htrace]
    exact List.mem_append.mpr (Or.inr hmem)
  have hSat := gridBranch_poison_implies_satisfiable cnf w x hw hx
    (traceAssignment trace) hvars tail hgrid hAgreeTail
  refine ⟨hSat, ?_⟩
  intro v b hmem hv
  exact traceAssignment_agrees selected trace hNoConflict v (hW v hv) b hmem


theorem forceSecond_poison_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin w) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx (.forceSecond i) trace .poison) :
    trace = [(i.val, true)] := by
  cases h with
  | step n v b n' dest rest hq hn hr =>
      simp [query] at hq
      subst v
      cases b
      · simp [next] at hn
        subst n'
        exact False.elim (no_poison_from_exitZ cnf w x hw hx rest hr)
      · simp [next] at hn
        subst n'
        cases hr with
        | stop n hq => simp
        | step n v b n' dest rest hq hn hr => simp [query] at hq

theorem forceFirst_poison_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin w) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx (.forceFirst i) trace .poison) :
    trace = [(i.val, false), (i.val, true)] := by
  cases h with
  | step n v b n' dest rest hq hn hr =>
      simp [query] at hq
      subst v
      cases b
      · simp [next] at hn
        subst n'
        have htail := forceSecond_poison_exact cnf w x hw hx i rest hr
        simp [htail]
      · simp [next] at hn
        subst n'
        exact False.elim (no_poison_from_exitZ cnf w x hw hx rest hr)

theorem pairSecondOne_poison_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx (.pairSecondOne i) trace .poison) :
    trace = [(markerOne w i.val, true)] := by
  cases h with
  | step n v b n' dest rest hq hn hr =>
      simp [query, markerOne] at hq
      subst v
      cases b
      · simp [next] at hn
        subst n'
        exact False.elim (no_poison_from_exitZ cnf w x hw hx rest hr)
      · simp [next] at hn
        subst n'
        cases hr with
        | stop n hq => simp [markerOne]
        | step n v b n' dest rest hq hn hr => simp [query] at hq

theorem pairFirstOne_poison_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx (.pairFirstOne i) trace .poison) :
    trace = [(markerOne w i.val, false), (markerOne w i.val, true)] := by
  cases h with
  | step n v b n' dest rest hq hn hr =>
      simp [query, markerOne] at hq
      subst v
      cases b
      · simp [next] at hn
        subst n'
        have htail := pairSecondOne_poison_exact cnf w x hw hx i rest hr
        simp [markerOne, htail]
      · simp [next] at hn
        subst n'
        exact False.elim (no_poison_from_exitZ cnf w x hw hx rest hr)

theorem pairSecondZero_poison_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx (.pairSecondZero i) trace .poison) :
    trace = [(markerZero w i.val, true), (markerOne w i.val, false),
      (markerOne w i.val, true)] := by
  cases h with
  | step n v b n' dest rest hq hn hr =>
      simp [query, markerZero] at hq
      subst v
      cases b
      · simp [next] at hn
        subst n'
        exact False.elim (no_poison_from_exitZ cnf w x hw hx rest hr)
      · simp [next] at hn
        subst n'
        have htail := pairFirstOne_poison_exact cnf w x hw hx i rest hr
        simp [markerZero, markerOne, htail]

theorem pairFirstZero_poison_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (h : Run cnf w x hw hx (.pairFirstZero i) trace .poison) :
    trace = [(markerZero w i.val, false), (markerZero w i.val, true),
      (markerOne w i.val, false), (markerOne w i.val, true)] := by
  cases h with
  | step n v b n' dest rest hq hn hr =>
      simp [query, markerZero] at hq
      subst v
      cases b
      · simp [next] at hn
        subst n'
        have htail := pairSecondZero_poison_exact cnf w x hw hx i rest hr
        simp [markerZero, markerOne, htail]
      · simp [next] at hn
        subst n'
        exact False.elim (no_poison_from_exitZ cnf w x hw hx rest hr)



theorem forceFirst_conflict_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin w) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.forceFirst i) trace .poison) :
    ∀ v, Conflict trace v ↔ v = i.val := by
  rw [forceFirst_poison_exact cnf w x hw hx i trace hRun]
  intro v
  simp [Conflict]

theorem pairFirstZero_conflict_exact (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.pairFirstZero i) trace .poison) :
    ∀ v, Conflict trace v ↔
      v = markerZero w i.val ∨ v = markerOne w i.val := by
  rw [pairFirstZero_poison_exact cnf w x hw hx i trace hRun]
  intro v
  simp [Conflict, markerZero, markerOne]
theorem pairSelector_poison_decomp (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.selectPair i) trace .poison) :
    (∃ j t, Run cnf w x hw hx (.pairFirstZero j) t .poison) ∨
      ∃ t, Run cnf w x hw hx (.mainX ⟨0, hx⟩) t .poison := by
  induction h : x - i.val using Nat.strong_induction_on generalizing i trace with
  | h n ih =>
      cases hRun with
      | step n v b n' dest rest hq hn hr =>
          simp [query, selectorPairVar] at hq
          subst v
          cases b
          · simp [next] at hn
            subst n'
            exact Or.inl ⟨i, rest, hr⟩
          · by_cases hlt : i.val + 1 < x
            · simp [next, hlt] at hn
              subst n'
              have hsub : x - (i.val + 1) < x - i.val := by
                rw [Nat.sub_succ]
                exact Nat.sub_lt (Nat.sub_pos_of_lt i.isLt) Nat.zero_lt_one
              have hltN : x - (i.val + 1) < n := by rw [← h]; exact hsub
              exact ih (x - (i.val + 1)) hltN ⟨i.val + 1, hlt⟩
                rest hr rfl
            · simp [next, hlt] at hn
              subst n'
              exact Or.inr ⟨rest, hr⟩

theorem pairSelector_poison_decomp_with_prefix (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin x) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.selectPair i) trace .poison) :
    (∃ tracePrefix j t, trace = tracePrefix ++ t ∧
      Run cnf w x hw hx (.pairFirstZero j) t .poison) ∨
    ∃ tracePrefix t, trace = tracePrefix ++ t ∧
      Run cnf w x hw hx (.mainX ⟨0, hx⟩) t .poison := by
  induction h : x - i.val using Nat.strong_induction_on generalizing i trace with
  | h n ih =>
      cases hRun with
      | step n v b n' dest rest hq hn hr =>
          simp [query, selectorPairVar] at hq
          subst v
          cases b
          · simp [next] at hn
            subst n'
            exact Or.inl ⟨[(selectorPairVar w x i.val, false)], i, rest,
              by simp [selectorPairVar], hr⟩
          · by_cases hlt : i.val + 1 < x
            · simp [next, hlt] at hn
              subst n'
              have hsub : x - (i.val + 1) < x - i.val := by
                rw [Nat.sub_succ]
                exact Nat.sub_lt (Nat.sub_pos_of_lt i.isLt) Nat.zero_lt_one
              have hltN : x - (i.val + 1) < n := by rw [← h]; exact hsub
              rcases ih (x - (i.val + 1)) hltN ⟨i.val + 1, hlt⟩
                  rest hr rfl with hpair | hmain
              · rcases hpair with ⟨tracePrefix, j, t, htrace, hpath⟩
                exact Or.inl ⟨(selectorPairVar w x i.val, true) :: tracePrefix,
                  j, t, by simp [selectorPairVar, htrace], hpath⟩
              · rcases hmain with ⟨tracePrefix, t, htrace, hpath⟩
                exact Or.inr ⟨(selectorPairVar w x i.val, true) :: tracePrefix,
                  t, by simp [selectorPairVar, htrace], hpath⟩
            · simp [next, hlt] at hn
              subst n'
              exact Or.inr ⟨[(selectorPairVar w x i.val, true)], rest,
                by simp [selectorPairVar], hr⟩

theorem selector_poison_decomp (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin w) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.selectW i) trace .poison) :
    (∃ j t, Run cnf w x hw hx (.forceFirst j) t .poison) ∨
      (∃ j t, Run cnf w x hw hx (.pairFirstZero j) t .poison) ∨
      ∃ t, Run cnf w x hw hx (.mainX ⟨0, hx⟩) t .poison := by
  induction h : (w - i.val) + x using Nat.strong_induction_on
      generalizing i trace with
  | h n ih =>
      cases hRun with
      | step n v b n' dest rest hq hn hr =>
          simp [query, selectorWVar] at hq
          subst v
          cases b
          · simp [next] at hn
            subst n'
            exact Or.inl ⟨i, rest, hr⟩
          · by_cases hlt : i.val + 1 < w
            · simp [next, hlt] at hn
              subst n'
              have hsub : (w - (i.val + 1)) + x < (w - i.val) + x := by
                rw [Nat.sub_succ]
                exact Nat.add_lt_add_right
                  (Nat.sub_lt (Nat.sub_pos_of_lt i.isLt) Nat.zero_lt_one) _
              have hltN : (w - (i.val + 1)) + x < n := by rw [← h]; exact hsub
              exact ih ((w - (i.val + 1)) + x) hltN ⟨i.val + 1, hlt⟩
                rest hr rfl
            · simp [next, hlt] at hn
              subst n'
              have hpair := pairSelector_poison_decomp cnf w x hw hx
                ⟨0, hx⟩ rest hr
              rcases hpair with hpair | hmain
              · exact Or.inr (Or.inl hpair)
              · exact Or.inr (Or.inr hmain)
theorem rootSelector_poison_decomp (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (i : Fin w) (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.selectW i) trace .poison) :
    (∃ tracePrefix j t, trace = tracePrefix ++ t ∧
      Run cnf w x hw hx (.forceFirst j) t .poison) ∨
    (∃ tracePrefix j t, trace = tracePrefix ++ t ∧
      Run cnf w x hw hx (.pairFirstZero j) t .poison) ∨
    ∃ tracePrefix t, trace = tracePrefix ++ t ∧
      Run cnf w x hw hx (.mainX ⟨0, hx⟩) t .poison := by
  induction h : (w - i.val) + x using Nat.strong_induction_on
      generalizing i trace with
  | h n ih =>
      cases hRun with
      | step n v b n' dest rest hq hn hr =>
          simp [query, selectorWVar] at hq
          subst v
          cases b
          · simp [next] at hn
            subst n'
            exact Or.inl ⟨[(selectorWVar w x i.val, false)], i, rest,
              by simp [selectorWVar], hr⟩
          · by_cases hlt : i.val + 1 < w
            · simp [next, hlt] at hn
              subst n'
              have hsub : (w - (i.val + 1)) + x < (w - i.val) + x := by
                rw [Nat.sub_succ]
                exact Nat.add_lt_add_right
                  (Nat.sub_lt (Nat.sub_pos_of_lt i.isLt) Nat.zero_lt_one) _
              have hltN : (w - (i.val + 1)) + x < n := by rw [← h]; exact hsub
              rcases ih ((w - (i.val + 1)) + x) hltN ⟨i.val + 1, hlt⟩
                  rest hr rfl with hforce | hmore
              · rcases hforce with ⟨tracePrefix, j, t, htrace, hpath⟩
                exact Or.inl ⟨(selectorWVar w x i.val, true) :: tracePrefix,
                  j, t, by simp [selectorWVar, htrace], hpath⟩
              · rcases hmore with hpair | hmain
                · rcases hpair with ⟨tracePrefix, j, t, htrace, hpath⟩
                  exact Or.inr (Or.inl ⟨(selectorWVar w x i.val, true) :: tracePrefix,
                    j, t, by simp [selectorWVar, htrace], hpath⟩)
                · rcases hmain with ⟨tracePrefix, t, htrace, hpath⟩
                  exact Or.inr (Or.inr ⟨(selectorWVar w x i.val, true) :: tracePrefix,
                    t, by simp [selectorWVar, htrace], hpath⟩)
            · simp [next, hlt] at hn
              subst n'
              rcases pairSelector_poison_decomp_with_prefix cnf w x hw hx
                  ⟨0, hx⟩ rest hr with hpair | hmain
              · rcases hpair with ⟨tracePrefix, j, t, htrace, hpath⟩
                exact Or.inr (Or.inl ⟨(selectorWVar w x i.val, true) :: tracePrefix,
                  j, t, by simp [selectorWVar, htrace], hpath⟩)
              · rcases hmain with ⟨tracePrefix, t, htrace, hpath⟩
                exact Or.inr (Or.inr ⟨(selectorWVar w x i.val, true) :: tracePrefix,
                  t, by simp [selectorWVar, htrace], hpath⟩)
theorem root_poison_decomp_to_force_marker_or_checker
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison) :
    (∃ tracePrefix j t, trace = tracePrefix ++ t ∧
      Run cnf w x hw hx (.forceFirst j) t .poison) ∨
    (∃ tracePrefix j t, trace = tracePrefix ++ t ∧
      Run cnf w x hw hx (.pairFirstZero j) t .poison) ∨
    ∃ tracePrefix tail,
      trace = tracePrefix ++ tail ∧
      Run cnf w x hw hx (.grid ⟨0, Nat.succ_pos _⟩
        ⟨0, Nat.succ_pos _⟩) tail .poison := by
  rcases rootSelector_poison_decomp cnf w x hw hx ⟨0, hw⟩ trace hRun with
    hforce | hrest
  · exact Or.inl hforce
  · rcases hrest with hpair | hmain
    · exact Or.inr (Or.inl hpair)
    · rcases hmain with ⟨pre, mainTrace, htrace, hmainRun⟩
      obtain ⟨middle, tail, hmainTrace, hgridRun⟩ :=
        mainX_poison_reaches_grid cnf w x hw hx ⟨0, hx⟩ mainTrace hmainRun
      refine Or.inr (Or.inr ⟨pre ++ middle, tail, ?_, hgridRun⟩)
      simp [htrace, hmainTrace, List.append_assoc]


#print axioms encode_injective
#print axioms no_poison_from_exitZ
#print axioms forceFirst_poison_exact
#print axioms mainX_poison_reaches_grid
#print axioms mainX_poison_forces_its_marker_conflict
#print axioms mainX_poison_reaches_later_stage
#print axioms mainPath_poison_observes_each_existential
#print axioms mainPath_x_matches_single_selected_marker
#print axioms gridBranch_poison_implies_satisfiable
#print axioms mainPoison_satisfiable_from_consistent_trace
#print axioms mainX_marker_membership_forces_opposite_value
#print axioms root_poison_decomp_to_force_marker_or_checker

end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

/-- The existing injective node encoding gives a polynomial bound in the
clause count, maximum clause width, and selector counts. -/
theorem graph_card_le (cnf : CNF) (w x : Nat) :
    Fintype.card (Graph cnf w x) ≤
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 := by
  have hinj := Fintype.card_le_of_injective (encode cnf w x) (encode_injective cnf w x)
  have hcode : Fintype.card (Code cnf w x) =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 := by
    simp only [Code, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    omega
  rw [hcode] at hinj
  exact hinj

/-- Every queried label lies in a finite initial interval; this includes the
fresh selector and exit labels, not only original CNF variables. -/
theorem query_label_lt (cnf : CNF) (w x : Nat) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w)
    (n : Graph cnf w x) (v : Nat) (hq : query cnf w x n = some v) :
    v < 2 * w + 3 * x + 1 := by
  cases n with
  | selectW i =>
      simp [query, selectorWVar] at hq
      subst v
      have hi := i.isLt
      omega
  | selectPair i =>
      simp [query, selectorPairVar] at hq
      subst v
      have hi := i.isLt
      omega
  | forceFirst i | forceSecond i =>
      simp [query] at hq
      subst v
      have hi := i.isLt
      omega
  | pairFirstZero i | pairSecondZero i =>
      simp [query, markerZero] at hq
      subst v
      have hi := i.isLt
      omega
  | pairFirstOne i | pairSecondOne i =>
      simp [query, markerOne] at hq
      subst v
      have hi := i.isLt
      omega
  | mainX i =>
      simp [query] at hq
      subst v
      have hi := i.isLt
      omega
  | mainMarkerFirst i b | mainMarkerSecond i b =>
      cases b <;> simp [query, markerOne, markerZero] at hq <;>
        subst v <;> have hi := i.isLt <;> omega
  | grid i j =>
      cases hqLit : queryLiteral cnf (.grid i j) with
      | none => simp [query, hqLit] at hq
      | some lit =>
          have hv : lit.1 = v := by simpa [query, hqLit] using hq
          obtain ⟨clause, rest, tail, hc, hl⟩ := queryLiteral_shape cnf i j lit hqLit
          have hlt := hvars clause (head_drop_mem cnf i.val clause rest hc)
            lit (head_drop_mem clause j.val lit tail hl)
          omega
  | exitZ =>
      simp [query, exitVar] at hq
      omega
  | ordinaryPositive | ordinaryNegative | poison => simp [query] at hq


end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

/-- Decode the explicit disjoint-sum node code without classical choice. -/
def decode (cnf : CNF) (w x : Nat) : Code cnf w x → Graph cnf w x
  | .inl i => .selectW i
  | .inr (.inl i) => .selectPair i
  | .inr (.inr (.inl (i, false))) => .forceFirst i
  | .inr (.inr (.inl (i, true))) => .forceSecond i
  | .inr (.inr (.inr (.inl (i, k)))) =>
      if k = 0 then .pairFirstZero i
      else if k = 1 then .pairSecondZero i
      else if k = 2 then .pairFirstOne i
      else .pairSecondOne i
  | .inr (.inr (.inr (.inr (.inl i)))) => .mainX i
  | .inr (.inr (.inr (.inr (.inr (.inl (i, false, b)))))) => .mainMarkerFirst i b
  | .inr (.inr (.inr (.inr (.inr (.inl (i, true, b)))))) => .mainMarkerSecond i b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))) => .grid i j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
      if k = 0 then .exitZ
      else if k = 1 then .ordinaryPositive
      else if k = 2 then .ordinaryNegative
      else .poison

theorem decode_encode (cnf : CNF) (w x : Nat) (n : Graph cnf w x) :
    decode cnf w x (encode cnf w x n) = n := by
  cases n <;> simp [encode, decode, terminalCode]

theorem encode_decode (cnf : CNF) (w x : Nat) (c : Code cnf w x) :
    encode cnf w x (decode cnf w x c) = c := by
  rcases c with i | i | ⟨i, b⟩ | ⟨i, k⟩ | i | ⟨i, phase, bit⟩ | ⟨i, j⟩ | k
  · rfl
  · rfl
  · cases b <;> rfl
  · fin_cases k <;> rfl
  · rfl
  · cases phase <;> rfl
  · rfl
  · fin_cases k <;> rfl

/-- A constructive, exact representation of the finite node type. This alone
makes no claim about the bit complexity of building the whole graph. -/
def nodeCodeEquiv (cnf : CNF) (w x : Nat) : Graph cnf w x ≃ Code cnf w x where
  toFun := encode cnf w x
  invFun := decode cnf w x
  left_inv := decode_encode cnf w x
  right_inv := encode_decode cnf w x

/-- Executable list of all codes, built directly from finite ranges rather
than extracting a list from a classical finite-set instance. -/
def enumerateCodes (cnf : CNF) (w x : Nat) : List (Code cnf w x) :=
  (List.finRange w).map Sum.inl ++
  (List.finRange x).map (fun i => Sum.inr (Sum.inl i)) ++
  ((List.finRange w).product [false, true]).map
    (fun p => Sum.inr (Sum.inr (Sum.inl p))) ++
  ((List.finRange x).product (List.finRange 4)).map
    (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) ++
  (List.finRange x).map
    (fun i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) ++
  ((List.finRange x).product ([false, true].product [false, true])).map
    (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) ++
  ((List.finRange (cnf.length + 1)).product (List.finRange (maxWidth cnf + 1))).map
    (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) ++
  (List.finRange 4).map (terminalCode cnf w x)

theorem mem_enumerateCodes (cnf : CNF) (w x : Nat) (c : Code cnf w x) :
    c ∈ enumerateCodes cnf w x := by
  rcases c with i | i | ⟨i, b⟩ | ⟨i, k⟩ | i | ⟨i, phase, bit⟩ | ⟨i, j⟩ | k <;>
    simp [enumerateCodes, terminalCode]

/-- Exact number of emitted codes, including the empty formula. -/
theorem enumerateCodes_length (cnf : CNF) (w x : Nat) :
    (enumerateCodes cnf w x).length =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 := by
  have productLength {α β : Type} (a : List α) (b : List β) :
      (a.product b).length = a.length * b.length := by
    simpa [SProd.sprod] using List.length_product a b
  simp [enumerateCodes, productLength]
  omega


end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

/-- Reserve a band above every finite-grid state. -/
def gridBand (cnf : CNF) : Nat :=
  (cnf.length + 1) * (maxWidth cnf + 1) + 3

def mainBase (cnf : CNF) (x : Nat) : Nat := gridBand cnf + 3 + 3 * x
def pairBase (cnf : CNF) (x : Nat) : Nat := mainBase cnf x + 1
def wBase (cnf : CNF) (w x : Nat) : Nat := pairBase cnf x + x + 2

def acyclicRank (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) : Graph cnf w x → Nat
  | .selectW i => wBase cnf w x + (w - i.val)
  | .selectPair i => pairBase cnf x + (x - i.val)
  | .forceFirst _ => 4
  | .forceSecond _ => 3
  | .pairFirstZero _ => 6
  | .pairSecondZero _ => 5
  | .pairFirstOne _ => 4
  | .pairSecondOne _ => 3
  | .mainX i => gridBand cnf + 3 + 3 * (x - i.val)
  | .mainMarkerFirst i _ => gridBand cnf + 2 + 3 * (x - i.val)
  | .mainMarkerSecond i _ => gridBand cnf + 1 + 3 * (x - i.val)
  | .grid i j => 2 + QueryDAG.FiniteGridChecker.rank cnf (maxWidth cnf) (.grid i j)
  | .exitZ => 1
  | .ordinaryPositive | .ordinaryNegative | .poison => 0

/-- Finite-grid ranks are bounded by the allocated band. -/
theorem grid_rank_below_band (cnf : CNF)
    (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1)) :
    2 + QueryDAG.FiniteGridChecker.rank cnf (maxWidth cnf) (.grid i j) < gridBand cnf := by
  unfold gridBand QueryDAG.FiniteGridChecker.rank
  have hi : i.val ≤ cnf.length := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ maxWidth cnf := Nat.le_of_lt_succ j.isLt
  have hmul : (cnf.length - i.val) * (maxWidth cnf + 1) ≤
      cnf.length * (maxWidth cnf + 1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsum := Nat.add_le_add hmul (Nat.sub_le (maxWidth cnf) j.val)
  have hfactor : (cnf.length + 1) * (maxWidth cnf + 1) =
      cnf.length * (maxWidth cnf + 1) + (maxWidth cnf + 1) := by
    rw [Nat.add_mul]
    simp
  change 2 + ((cnf.length - i.val) * (maxWidth cnf + 1) +
      (maxWidth cnf - j.val)) < (cnf.length + 1) * (maxWidth cnf + 1) + 3
  omega

/-- Every genuine outgoing edge from a queried node strictly decreases the
    explicit natural-number potential. Terminal self-loops are excluded by
    the `query = some v` premise. -/
theorem query_next_rank_lt (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) (v : Nat) (b : Bool)
    (hq : query cnf w x n = some v) :
    acyclicRank cnf w x hw hx (next cnf w x hw hx n b) <
      acyclicRank cnf w x hw hx n := by
  cases n with
  | selectW i =>
      cases b
      · simp [next, acyclicRank, mainBase, pairBase, wBase, gridBand]
        omega
      · simp [next, acyclicRank, mainBase, pairBase, wBase]
        split_ifs <;> simp [acyclicRank] <;> omega
  | selectPair i =>
      cases b
      · simp [next, acyclicRank, mainBase, pairBase, wBase, gridBand]
        omega
      · simp [next, acyclicRank, mainBase, pairBase, wBase]
        split_ifs <;> simp [acyclicRank] <;> omega
  | forceFirst i =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | forceSecond i =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | pairFirstZero i =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | pairSecondZero i =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | pairFirstOne i =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | pairSecondOne i =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | mainX i =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | mainMarkerFirst i bit =>
      cases b <;> simp [next, acyclicRank] <;> omega
  | mainMarkerSecond i bit =>
      cases b
      · simp [next, acyclicRank, gridBand]
        omega
      · by_cases hmore : i.val + 1 < x
        · simp [next, hmore, acyclicRank]
          omega
        · simp [next, hmore, acyclicRank]
          have hgrid := grid_rank_below_band cnf
            ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩
          have hpos : 0 < x - i.val := Nat.sub_pos_of_lt i.isLt
          have hgridRank :
              QueryDAG.FiniteGridChecker.rank cnf (maxWidth cnf)
                  (.grid (⟨0, Nat.zero_lt_succ _⟩) (⟨0, Nat.zero_lt_succ _⟩)) <
                gridBand cnf := by
            have hh := hgrid
            simp only [QueryDAG.FiniteGridChecker.rank] at hh ⊢
            omega
          have hgrid2 := Nat.add_lt_add_left hgridRank 2
          have hcur : 2 + gridBand cnf <
              gridBand cnf + 1 + 3 * (x - i.val) := by omega
          exact hgrid2.trans hcur
  | grid i j =>
      cases hlit : queryLiteral cnf (.grid i j) with
      | none => simp [query, hlit] at hq
      | some lit =>
          have hb := queryLiteral_bounds cnf i j lit hlit
          rcases hb with ⟨hi, hj⟩
          cases b <;> cases hbit : lit.2 <;>
            simp [next, acyclicRank, query, hi, hj, hlit, hbit] <;>
            first
            | exact nextOnTrue_rank_lt cnf (maxWidth cnf) i j hi
            | exact nextOnFalse_rank_lt cnf (maxWidth cnf) i j hj
  | exitZ =>
      cases b <;> simp [next, acyclicRank]
  | ordinaryPositive => simp [query] at hq
  | ordinaryNegative => simp [query] at hq
  | poison => simp [query] at hq

end QueryDAG.ExplicitReductionDAG

namespace QueryDAG.ExplicitReductionDAG

open QueryDAG.FiniteGridChecker

def normalizeNode (cnf : CNF) (w x : Nat) (n : Graph cnf w x) : Graph cnf w x :=
  if query cnf w x n = none then terminalTarget cnf w x n else n

def compressedNext (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) (b : Bool) : Graph cnf w x :=
  normalizeNode cnf w x (next cnf w x hw hx n b)

theorem terminalTarget_rank_le (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) :
    acyclicRank cnf w x hw hx (terminalTarget cnf w x n) ≤
      acyclicRank cnf w x hw hx n := by
  cases n <;> simp [terminalTarget, acyclicRank, gridBand, mainBase, pairBase, wBase]
    <;> (try split_ifs) <;> (try simp [acyclicRank]) <;> omega

theorem normalize_rank_le (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) :
    acyclicRank cnf w x hw hx (normalizeNode cnf w x n) ≤ acyclicRank cnf w x hw hx n := by
  unfold normalizeNode
  split_ifs
  · exact terminalTarget_rank_le cnf w x hw hx n
  · exact Nat.le_refl _

theorem compressedNext_rank_lt (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) (v : Nat) (b : Bool)
    (hq : query cnf w x n = some v) :
    acyclicRank cnf w x hw hx (compressedNext cnf w x hw hx n b) <
      acyclicRank cnf w x hw hx n := by
  unfold compressedNext
  have hnext := query_next_rank_lt cnf w x hw hx n v b hq
  exact lt_of_le_of_lt
    (normalize_rank_le cnf w x hw hx (next cnf w x hw hx n b)) hnext

end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

/-- One explicit adjacency row. If `label = none`, the successor fields are
ignored; a compressed run only follows rows with a query label. -/
structure EncodedRow (cnf : CNF) (w x : Nat) where
  source : Code cnf w x
  label : Option Nat
  whenFalse : Code cnf w x
  whenTrue : Code cnf w x

def encodedRow (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (c : Code cnf w x) : EncodedRow cnf w x :=
  let n := decode cnf w x c
  ⟨c, query cnf w x n,
    encode cnf w x (compressedNext cnf w x hw hx n false),
    encode cnf w x (compressedNext cnf w x hw hx n true)⟩

/-- The fully explicit table is generated by a constructive enumeration of
node codes. It has exactly one row per enumerated code. -/
def encodedRows (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    List (EncodedRow cnf w x) :=
  (enumerateCodes cnf w x).map (encodedRow cnf w x hw hx)

theorem encodedRows_length (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    (encodedRows cnf w x hw hx).length =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 := by
  simp [encodedRows, enumerateCodes_length]

/-- Every graph node has a row with its exact query and compressed successors. -/
theorem encodedRows_complete (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) :
    ∃ row ∈ encodedRows cnf w x hw hx,
      row.source = encode cnf w x n ∧ row.label = query cnf w x n ∧
      row.whenFalse = encode cnf w x (compressedNext cnf w x hw hx n false) ∧
      row.whenTrue = encode cnf w x (compressedNext cnf w x hw hx n true) := by
  refine ⟨encodedRow cnf w x hw hx (encode cnf w x n), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨encode cnf w x n, mem_enumerateCodes cnf w x _, rfl⟩
  · simp [encodedRow, decode_encode]

/-- All queried edges in the emitted rows have strictly decreasing node rank. -/
theorem encodedRows_edges_acyclic (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (row : EncodedRow cnf w x) (hrow : row ∈ encodedRows cnf w x hw hx)
    (v : Nat) (hlabel : row.label = some v) :
    acyclicRank cnf w x hw hx (decode cnf w x row.whenFalse) <
      acyclicRank cnf w x hw hx (decode cnf w x row.source) ∧
    acyclicRank cnf w x hw hx (decode cnf w x row.whenTrue) <
      acyclicRank cnf w x hw hx (decode cnf w x row.source) := by
  rcases List.mem_map.mp hrow with ⟨c, _, rfl⟩
  simp only [encodedRow, decode_encode] at hlabel ⊢
  exact ⟨compressedNext_rank_lt cnf w x hw hx _ v false hlabel,
    compressedNext_rank_lt cnf w x hw hx _ v true hlabel⟩

/-- Execution of the normalized row transitions. Queryless rows stop at
their normalized target; their stored successor fields are not traversed. -/
inductive EncodedRun (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    Graph cnf w x → List (Nat × Bool) → Graph cnf w x → Prop
  | stop (n : Graph cnf w x) (hq : query cnf w x n = none) :
      EncodedRun cnf w x hw hx n [] (normalizeNode cnf w x n)
  | step (n : Graph cnf w x) (v : Nat) (b : Bool)
      (n' dest : Graph cnf w x) (rest : List (Nat × Bool))
      (hq : query cnf w x n = some v)
      (hn : compressedNext cnf w x hw hx n b = n')
      (hr : EncodedRun cnf w x hw hx n' rest dest) :
      EncodedRun cnf w x hw hx n ((v, b) :: rest) dest

/-- Every normalized query trace is at most the starting rank in length. -/
theorem compressedRun_length_le_rank (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x)
    {n dest : Graph cnf w x} {trace : List (Nat × Bool)}
    (hrun : EncodedRun cnf w x hw hx n trace dest) :
    trace.length ≤ acyclicRank cnf w x hw hx n := by
  induction hrun with
  | stop n hq => simp
  | step n v b n' dest rest hq hn hr ih =>
      have hlt := compressedNext_rank_lt cnf w x hw hx n v b hq
      rw [hn] at hlt
      simp only [List.length_cons]
      omega

/-- Consequently, the actual root has a polynomial-length query trace. -/
theorem root_compressedRun_length_bound (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x)
    {dest : Graph cnf w x} {trace : List (Nat × Bool)}
    (hrun : EncodedRun cnf w x hw hx (.selectW ⟨0, hw⟩) trace dest) :
    trace.length ≤ (cnf.length + 1) * (maxWidth cnf + 1) + 9 + 4 * x + w := by
  have h := compressedRun_length_le_rank cnf w x hw hx hrun
  simp [acyclicRank, wBase, pairBase, mainBase, gridBand] at h
  omega


end QueryDAG.ExplicitReductionDAG


