-- Prove2me | Definitions.hex_df.hex_c1.Def_P06_QueryRootReductionModel
-- name    : P06_QueryRootReductionModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:37:42.040196+00:00
-- url     : https://prove2.me/theorems/dfc1ffcf-f846-554d-8c8d-e24df3c786a4
-- title:
--   Finite selector-root query semantics
-- statement:
--   A finite clause-query grid with selector, forcing, and main-path node types; strong blockers; exact satisfying-extension soundness; a finite QBF assignment merge; explicit graph-size and query-label bounds; and a rank decreasing on every queried next-edge.
-- source:
--   Formalized from P06 query-DAG research artifacts; no originality claim.

import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith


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

def embedGrid (cnf : CNF) (w x : Nat) :
    GridNode cnf (maxWidth cnf) → Graph cnf w x
  | .grid i j => .grid i j
  | .poison => .poison
  | .ordinary => .ordinaryPositive

/-- A poison-reaching execution of the finite clause grid lifts to the
actual glued query graph, preserving every variable and answer in its trace. -/
theorem gridPoisonRun_lifts
    (a : Nat → Bool) (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (s : GridNode cnf (maxWidth cnf)) (trace : List (Nat × Bool))
    (dest : QueryDAG.FiniteGridChecker.Node cnf.length (maxWidth cnf))
    (h : GridRun a cnf s trace dest) :
    dest = .poison → Run cnf w x hw hx (embedGrid cnf w x s) trace .poison := by
  induction h with
  | stop s hnext =>
      intro hdest
      cases s with
      | poison =>
          exact Run.stop .poison rfl
      | ordinary =>
          simp [terminalNode] at hdest
      | grid i j =>
          have hq : queryLiteral cnf (.grid i j) = none := by
            cases hquery : queryLiteral cnf (.grid i j) with
            | none => rfl
            | some lit =>
                have hb := queryLiteral_bounds cnf i j lit hquery
                have hn : nextState a cnf (.grid i j) ≠ none := by
                  by_cases heq : a lit.1 == lit.2 <;>
                    simp [nextState, hb.1, hb.2, hquery, heq]
                exact False.elim (hn hnext)
          have hi : i.val = cnf.length := by
            by_contra hne
            simp [terminalNode, hne] at hdest
          have hq' : query cnf w x (.grid i j) = none := by
            simp [query, hq]
          have hs := Run.stop (cnf := cnf) (w := w) (x := x) (hw := hw) (hx := hx)
            (.grid i j) hq'
          simpa [embedGrid, terminalTarget, hi] using hs
  | step s s' lit trace dest hq hn hr ih =>
      intro hdest
      cases s with
      | poison => simp [queryLiteral] at hq
      | ordinary => simp [queryLiteral] at hq
      | grid i j =>
          have hb := queryLiteral_bounds cnf i j lit hq
          by_cases heq : a lit.1 == lit.2
          · have hs : s' = .grid (nextOnTrue cnf (maxWidth cnf) i j hb.1).1
                (nextOnTrue cnf (maxWidth cnf) i j hb.1).2 := by
              apply Option.some.inj
              simpa [nextState, hb.1, hb.2, hq, heq] using hn.symm
            subst s'
            have hquery : query cnf w x (.grid i j) = some lit.1 := by
              simp [query, hq]
            have hstep : next cnf w x hw hx (.grid i j) (a lit.1) =
                .grid (nextOnTrue cnf (maxWidth cnf) i j hb.1).1
                  (nextOnTrue cnf (maxWidth cnf) i j hb.1).2 := by
              simp [next, hb.1, hb.2, hq, heq]
            exact Run.step (.grid i j) lit.1 (a lit.1) _ .poison trace
              hquery hstep (ih hdest)
          · have hs : s' = .grid (nextOnFalse cnf (maxWidth cnf) i j hb.2).1
                (nextOnFalse cnf (maxWidth cnf) i j hb.2).2 := by
              apply Option.some.inj
              simpa [nextState, hb.1, hb.2, hq, heq] using hn.symm
            subst s'
            have hquery : query cnf w x (.grid i j) = some lit.1 := by
              simp [query, hq]
            have hstep : next cnf w x hw hx (.grid i j) (a lit.1) =
                .grid (nextOnFalse cnf (maxWidth cnf) i j hb.2).1
                  (nextOnFalse cnf (maxWidth cnf) i j hb.2).2 := by
              simp [next, hb.1, hb.2, hq, heq]
            exact Run.step (.grid i j) lit.1 (a lit.1) _ .poison trace
              hquery hstep (ih hdest)

theorem gridRun_trace_agrees
    (a : Nat → Bool) (cnf : CNF) (s : GridNode cnf (maxWidth cnf))
    (trace : List (Nat × Bool))
    (dest : QueryDAG.FiniteGridChecker.Node cnf.length (maxWidth cnf))
    (h : GridRun a cnf s trace dest) :
    ∀ v b, (v, b) ∈ trace → a v = b := by
  induction h with
  | stop => simp
  | step s s' lit trace dest hq hn hr ih =>
      intro v b hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · cases hhead
        rfl
      · exact ih v b htail

/-- Any satisfying assignment supplies an actual conflict-free grid-to-poison
run in the constructed reduction graph. -/
theorem satisfyingAssignment_gives_gridPoisonRun
    (a : Nat → Bool) (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (hsat : cnfSatisfied a cnf = true) :
    ∃ trace,
      Run cnf w x hw hx (.grid 0 0) trace .poison ∧
      ∀ v, ¬ Conflict trace v := by
  obtain ⟨trace, hrun⟩ := (initialGrid_poison_iff_cnf_satisfied a cnf).2 hsat
  have hLift := gridPoisonRun_lifts a cnf w x hw hx (.grid 0 0) trace .poison hrun rfl
  refine ⟨trace, ?_, ?_⟩
  · simpa [embedGrid] using hLift
  · intro v hc
    obtain ⟨hzero, hone⟩ := hc
    have h0 := gridRun_trace_agrees a cnf (.grid 0 0) trace .poison hrun v false hzero
    have h1 := gridRun_trace_agrees a cnf (.grid 0 0) trace .poison hrun v true hone
    rw [h0] at h1
    cases h1

#print axioms gridPoisonRun_lifts
#print axioms satisfyingAssignment_gives_gridPoisonRun

end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

def mainMarker (w i : Nat) (b : Bool) : Nat :=
  if b then markerOne w i else markerZero w i

def mainPrelude (w : Nat) (a : Nat → Bool) : Nat → Nat → List (Nat × Bool)
  | _, 0 => []
  | i, len + 1 =>
      [(i, a i), (mainMarker w i (a i), false),
        (mainMarker w i (a i), true)] ++ mainPrelude w a (i + 1) len

/-- Given an actual continuation from the clause grid, the main reduction
branch has a corresponding poison-reaching run for every assignment to its
existential variables. The explicit prefix records the two opposite marker
answers forced for each queried existential bit. -/
theorem mainX_prepend_gridRun
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (a : Nat → Bool) (i : Fin x) (tail : List (Nat × Bool))
    (hgrid : Run cnf w x hw hx (.grid 0 0) tail .poison) :
    Run cnf w x hw hx (.mainX i)
      (mainPrelude w a i.val (x - i.val) ++ tail) .poison := by
  induction h : x - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
      have hpositive : 0 < x - i.val := Nat.sub_pos_of_lt i.isLt
      have hlength : x - i.val = Nat.succ (x - (i.val + 1)) := by omega
      have hsmaller : x - (i.val + 1) < n := by rw [← h]; omega
      let b := a i.val
      let m := mainMarker w i.val b
      let rest := mainPrelude w a (i.val + 1) (x - (i.val + 1)) ++ tail
      have hnext : Run cnf w x hw hx
          (next cnf w x hw hx (.mainMarkerSecond i b) true) rest .poison := by
        by_cases hmore : i.val + 1 < x
        · let i' : Fin x := ⟨i.val + 1, hmore⟩
          have hchild := ih (x - i'.val) (by simpa [i'] using hsmaller) i' rfl
          simpa [next, hmore, rest, i'] using hchild
        · have hz : x - (i.val + 1) = 0 := by omega
          simpa [next, hmore, rest, hz, mainPrelude] using hgrid
      have hsecond : Run cnf w x hw hx (.mainMarkerSecond i b)
          ((m, true) :: rest) .poison := by
        exact Run.step _ m true _ .poison rest
          (by simp [query, m, mainMarker]) rfl hnext
      have hfirst : Run cnf w x hw hx (.mainMarkerFirst i b)
          ((m, false) :: (m, true) :: rest) .poison := by
        exact Run.step _ m false _ .poison ((m, true) :: rest)
          (by simp [query, m, mainMarker]) (by simp [next]) hsecond
      have hmain : Run cnf w x hw hx (.mainX i)
          ((i.val, b) :: (m, false) :: (m, true) :: rest) .poison := by
        exact Run.step _ i.val b _ .poison ((m, false) :: (m, true) :: rest)
          (by simp [query]) (by simp [next]) hfirst
      rw [← h, hlength]
      simpa [mainPrelude, rest, b, m] using hmain

/-- A satisfying assignment constructs a poison-reaching main branch of the
actual reduction graph, followed by a conflict-free grid trace. -/
theorem satisfyingAssignment_gives_mainPoisonRun
    (a : Nat → Bool) (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (hsat : cnfSatisfied a cnf = true) :
    ∃ tail,
      Run cnf w x hw hx (.mainX ⟨0, hx⟩)
        (mainPrelude w a 0 x ++ tail) .poison ∧
      ∀ v, ¬ Conflict tail v := by
  obtain ⟨tail, hgrid, hcoherent⟩ :=
    satisfyingAssignment_gives_gridPoisonRun a cnf w x hw hx hsat
  refine ⟨tail, ?_, hcoherent⟩
  simpa using mainX_prepend_gridRun cnf w x hw hx a ⟨0, hx⟩ tail hgrid

#print axioms mainX_prepend_gridRun
#print axioms satisfyingAssignment_gives_mainPoisonRun

end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

def pairSelectPrelude (w x : Nat) : Nat → Nat → List (Nat × Bool)
  | _, 0 => []
  | i, len + 1 => (selectorPairVar w x i, true) :: pairSelectPrelude w x (i + 1) len

def wSelectPrelude (w x : Nat) : Nat → Nat → List (Nat × Bool)
  | _, 0 => []
  | i, len + 1 => (selectorWVar w x i, true) :: wSelectPrelude w x (i + 1) len

/-- Prepend the all-true pair-selector branch to an actual main-branch run. -/
theorem pairSelect_prepend_mainRun
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (i : Fin x) (tail : List (Nat × Bool))
    (hmain : Run cnf w x hw hx (.mainX ⟨0, hx⟩) tail .poison) :
    Run cnf w x hw hx (.selectPair i)
      (pairSelectPrelude w x i.val (x - i.val) ++ tail) .poison := by
  induction h : x - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
      have hlength : x - i.val = Nat.succ (x - (i.val + 1)) := by omega
      have hsmaller : x - (i.val + 1) < n := by rw [← h]; omega
      let rest := pairSelectPrelude w x (i.val + 1) (x - (i.val + 1)) ++ tail
      have hnext : Run cnf w x hw hx
          (next cnf w x hw hx (.selectPair i) true) rest .poison := by
        by_cases hmore : i.val + 1 < x
        · let i' : Fin x := ⟨i.val + 1, hmore⟩
          have hchild := ih (x - i'.val) (by simpa [i'] using hsmaller) i' rfl
          simpa [next, hmore, rest, i'] using hchild
        · have hz : x - (i.val + 1) = 0 := by omega
          simpa [next, hmore, rest, hz, pairSelectPrelude] using hmain
      have hrun : Run cnf w x hw hx (.selectPair i)
          ((selectorPairVar w x i.val, true) :: rest) .poison := by
        exact Run.step _ (selectorPairVar w x i.val) true _ .poison rest
          (by simp [query]) rfl hnext
      rw [← h, hlength]
      simpa [pairSelectPrelude, rest] using hrun

/-- Prepend the all-true W-selector branch to an actual pair-selector run. -/
theorem wSelect_prepend_pairRun
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (i : Fin w) (tail : List (Nat × Bool))
    (hpair : Run cnf w x hw hx (.selectPair ⟨0, hx⟩) tail .poison) :
    Run cnf w x hw hx (.selectW i)
      (wSelectPrelude w x i.val (w - i.val) ++ tail) .poison := by
  induction h : w - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
      have hlength : w - i.val = Nat.succ (w - (i.val + 1)) := by omega
      have hsmaller : w - (i.val + 1) < n := by rw [← h]; omega
      let rest := wSelectPrelude w x (i.val + 1) (w - (i.val + 1)) ++ tail
      have hnext : Run cnf w x hw hx
          (next cnf w x hw hx (.selectW i) true) rest .poison := by
        by_cases hmore : i.val + 1 < w
        · let i' : Fin w := ⟨i.val + 1, hmore⟩
          have hchild := ih (w - i'.val) (by simpa [i'] using hsmaller) i' rfl
          simpa [next, hmore, rest, i'] using hchild
        · have hz : w - (i.val + 1) = 0 := by omega
          simpa [next, hmore, rest, hz, wSelectPrelude] using hpair
      have hrun : Run cnf w x hw hx (.selectW i)
          ((selectorWVar w x i.val, true) :: rest) .poison := by
        exact Run.step _ (selectorWVar w x i.val) true _ .poison rest
          (by simp [query]) rfl hnext
      rw [← h, hlength]
      simpa [wSelectPrelude, rest] using hrun

/-- A satisfying CNF assignment gives a path from the actual selector root to
poison. Its grid suffix is conflict-free. The full selected-variable conflict
and budget arguments are separate. -/
theorem satisfyingAssignment_gives_rootPoisonRun
    (a : Nat → Bool) (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (hsat : cnfSatisfied a cnf = true) :
    ∃ tail,
      Run cnf w x hw hx (.selectW ⟨0, hw⟩)
        (wSelectPrelude w x 0 w ++ pairSelectPrelude w x 0 x ++
          mainPrelude w a 0 x ++ tail) .poison ∧
      ∀ v, ¬ Conflict tail v := by
  obtain ⟨tail, hmain, hcoherent⟩ :=
    satisfyingAssignment_gives_mainPoisonRun a cnf w x hw hx hsat
  have hp := pairSelect_prepend_mainRun cnf w x hw hx ⟨0, hx⟩
    (mainPrelude w a 0 x ++ tail) hmain
  have hr := wSelect_prepend_pairRun cnf w x hw hx ⟨0, hw⟩
    (pairSelectPrelude w x 0 x ++ mainPrelude w a 0 x ++ tail) (by simpa using hp)
  exact ⟨tail, by simpa [List.append_assoc] using hr, hcoherent⟩

#print axioms pairSelect_prepend_mainRun
#print axioms wSelect_prepend_pairRun
#print axioms satisfyingAssignment_gives_rootPoisonRun

end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

def chosenVariables (w x : Nat) (a : Nat → Bool) : Finset Nat :=
  Finset.range w ∪ (Finset.range x).image (fun i => mainMarker w i (!a i))

theorem mainMarker_injective (w i j : Nat) (b c : Bool)
    (h : mainMarker w i b = mainMarker w j c) : i = j ∧ b = c := by
  cases b <;> cases c <;> simp [mainMarker, markerZero, markerOne] at h ⊢ <;> omega

theorem chosenVariables_below_selectors (w x v : Nat) (a : Nat → Bool)
    (hv : v ∈ chosenVariables w x a) : v < w + 2 * x := by
  simp only [chosenVariables, Finset.mem_union, Finset.mem_range, Finset.mem_image] at hv
  rcases hv with hv | ⟨i, hi, rfl⟩
  · omega
  · cases h : a i <;> simp [mainMarker, markerZero, markerOne, h] <;> omega

/-- All W variables and exactly one fresh marker per existential variable
are selected, so the selected set meets the reduction's exact budget. -/
theorem chosenVariables_card (w x : Nat) (a : Nat → Bool) :
    (chosenVariables w x a).card = w + x := by
  have hinj : Function.Injective (fun i => mainMarker w i (!a i)) := by
    intro i j h
    exact (mainMarker_injective w i j (!a i) (!a j) h).1
  have hdisjoint : Disjoint (Finset.range w)
      ((Finset.range x).image (fun i => mainMarker w i (!a i))) := by
    apply Finset.disjoint_left.mpr
    intro v hv himage
    simp only [Finset.mem_range] at hv
    simp only [Finset.mem_image, Finset.mem_range] at himage
    obtain ⟨i, hi, hvi⟩ := himage
    subst v
    cases ha : a i <;> simp [mainMarker, markerZero, markerOne, ha] at hv <;> omega
  unfold chosenVariables
  rw [Finset.card_union_of_disjoint hdisjoint, Finset.card_range,
    Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem wSelectPrelude_variables (w x i len v : Nat) (b : Bool)
    (h : (v, b) ∈ wSelectPrelude w x i len) : w + 2 * x ≤ v := by
  induction len generalizing i with
  | zero => simp [wSelectPrelude] at h
  | succ len ih =>
      simp only [wSelectPrelude, List.mem_cons] at h
      rcases h with h | h
      · cases h; simp [selectorWVar]
      · exact ih (i + 1) h

theorem pairSelectPrelude_variables (w x i len v : Nat) (b : Bool)
    (h : (v, b) ∈ pairSelectPrelude w x i len) : w + 2 * x ≤ v := by
  induction len generalizing i with
  | zero => simp [pairSelectPrelude] at h
  | succ len ih =>
      simp only [pairSelectPrelude, List.mem_cons] at h
      rcases h with h | h
      · cases h; simp [selectorPairVar]; omega
      · exact ih (i + 1) h

theorem mainPrelude_member (w : Nat) (a : Nat → Bool) (i len v : Nat) (b : Bool)
    (h : (v, b) ∈ mainPrelude w a i len) :
    (∃ j, i ≤ j ∧ j < i + len ∧ v = j ∧ b = a j) ∨
    (∃ j, i ≤ j ∧ j < i + len ∧ v = mainMarker w j (a j)) := by
  induction len generalizing i with
  | zero => simp [mainPrelude] at h
  | succ len ih =>
      simp only [mainPrelude, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with h | h | h | h
      · have hv : v = i := by simpa using congrArg Prod.fst h
        have hb : b = a i := by simpa using congrArg Prod.snd h
        exact Or.inl ⟨i, by omega, by omega, hv, hb⟩
      · cases h; exact Or.inr ⟨i, by omega, by omega, rfl⟩
      · cases h; exact Or.inr ⟨i, by omega, by omega, rfl⟩
      · rcases ih (i + 1) h with ⟨j, hlo, hhi, hj, hb⟩ | ⟨j, hlo, hhi, hj⟩
        · exact Or.inl ⟨j, by omega, by omega, hj, hb⟩
        · exact Or.inr ⟨j, by omega, by omega, hj⟩

theorem gridRun_variables_below
    (a : Nat → Bool) (cnf : CNF) (w : Nat)
    (hbound : ∀ clause ∈ cnf, ∀ lit ∈ clause, lit.1 < w)
    (s : GridNode cnf (maxWidth cnf)) (trace : List (Nat × Bool))
    (dest : QueryDAG.FiniteGridChecker.Node cnf.length (maxWidth cnf))
    (h : GridRun a cnf s trace dest) :
    ∀ v b, (v, b) ∈ trace → v < w := by
  induction h with
  | stop => simp
  | step s s' lit trace dest hq hn hr ih =>
      intro v b hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · cases hhead
        cases s with
        | poison => simp [queryLiteral] at hq
        | ordinary => simp [queryLiteral] at hq
        | grid i j =>
            obtain ⟨clause, rest, tail, hc, hl⟩ := queryLiteral_shape cnf i j lit hq
            exact hbound clause (head_drop_mem cnf i.val clause rest hc)
              lit (head_drop_mem clause j.val lit tail hl)
      · exact ih v b htail

theorem chosen_mainPrelude_agrees
    (w x : Nat) (a : Nat → Bool) (hxw : x ≤ w)
    (v : Nat) (b : Bool) (hv : v ∈ chosenVariables w x a)
    (hmem : (v, b) ∈ mainPrelude w a 0 x) :
    v < w ∧ a v = b := by
  have hchosen := hv
  simp only [chosenVariables, Finset.mem_union, Finset.mem_range, Finset.mem_image] at hchosen
  rcases mainPrelude_member w a 0 x v b hmem with
    ⟨j, _, hj, hvj, hb⟩ | ⟨j, _, hj, hvj⟩
  · subst v
    exact ⟨by omega, hb.symm⟩
  · rcases hchosen with hsmall | ⟨i, hi, hvi⟩
    · subst v
      cases ha : a j <;> simp [mainMarker, markerZero, markerOne, ha] at hsmall <;> omega
    · have heq : mainMarker w j (a j) = mainMarker w i (!a i) := hvj.symm.trans hvi.symm
      obtain ⟨hji, hbit⟩ := mainMarker_injective w j i (a j) (!a i) heq
      subst j
      cases ha : a i <;> simp [ha] at hbit

theorem chosen_grid_agrees
    (w x : Nat) (a : Nat → Bool) (v : Nat) (b : Bool)
    (hv : v ∈ chosenVariables w x a)
    (hbound : v < w) (hagrees : a v = b) :
    v < w ∧ a v = b := ⟨hbound, hagrees⟩

/-- A satisfying assignment yields an actual root-to-poison run with no
conflict on W plus the marker opposite each existential answer. This is the
reverse path witness; the size bound and converse are separate obligations. -/
theorem satisfyingAssignment_gives_selectedConflictFree_rootRun
    (a : Nat → Bool) (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hbound : ∀ clause ∈ cnf, ∀ lit ∈ clause, lit.1 < w)
    (hsat : cnfSatisfied a cnf = true) :
    ∃ trace,
      Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison ∧
      ∀ v ∈ chosenVariables w x a, ¬ Conflict trace v := by
  obtain ⟨tail, hgrid⟩ := (initialGrid_poison_iff_cnf_satisfied a cnf).2 hsat
  have hlift := gridPoisonRun_lifts a cnf w x hw hx (.grid 0 0) tail .poison hgrid rfl
  have hmain := mainX_prepend_gridRun cnf w x hw hx a ⟨0, hx⟩ tail (by simpa [embedGrid] using hlift)
  have hpair := pairSelect_prepend_mainRun cnf w x hw hx ⟨0, hx⟩
    (mainPrelude w a 0 x ++ tail) (by simpa using hmain)
  have hroot := wSelect_prepend_pairRun cnf w x hw hx ⟨0, hw⟩
    (pairSelectPrelude w x 0 x ++ mainPrelude w a 0 x ++ tail) (by simpa using hpair)
  let trace := wSelectPrelude w x 0 w ++ pairSelectPrelude w x 0 x ++ mainPrelude w a 0 x ++ tail
  refine ⟨trace, ?_, ?_⟩
  · simpa [trace, List.append_assoc] using hroot
  · intro v hv hconf
    have htrace (b : Bool) (hmem : (v, b) ∈ trace) : a v = b := by
      have hless := chosenVariables_below_selectors w x v a hv
      simp only [trace, List.mem_append, or_assoc] at hmem
      rcases hmem with hwmem | hpmem | hmmem | htmem
      · have hge := wSelectPrelude_variables w x 0 w v b hwmem
        omega
      · have hge := pairSelectPrelude_variables w x 0 x v b hpmem
        omega
      · exact (chosen_mainPrelude_agrees w x a hxw v b hv hmmem).2
      · exact gridRun_trace_agrees a cnf (.grid 0 0) tail .poison hgrid v b htmem
    have h0 := htrace false hconf.1
    have h1 := htrace true hconf.2
    rw [h0] at h1
    cases h1

#print axioms mainMarker_injective
#print axioms chosenVariables_card
#print axioms chosen_mainPrelude_agrees
#print axioms satisfyingAssignment_gives_selectedConflictFree_rootRun

end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

theorem wSelectPrelude_member (w x i len v : Nat) (b : Bool)
    (h : (v, b) ∈ wSelectPrelude w x i len) :
    ∃ j, i ≤ j ∧ j < i + len ∧ v = selectorWVar w x j ∧ b = true := by
  induction len generalizing i with
  | zero => simp [wSelectPrelude] at h
  | succ len ih =>
      simp only [wSelectPrelude, List.mem_cons] at h
      rcases h with h | h
      · have hv : v = selectorWVar w x i := by simpa using congrArg Prod.fst h
        have hb : b = true := by simpa using congrArg Prod.snd h
        exact ⟨i, by omega, by omega, hv, hb⟩
      · obtain ⟨j, hlo, hhi, hv, hb⟩ := ih (i + 1) h
        exact ⟨j, by omega, by omega, hv, hb⟩

theorem pairSelectPrelude_member (w x i len v : Nat) (b : Bool)
    (h : (v, b) ∈ pairSelectPrelude w x i len) :
    ∃ j, i ≤ j ∧ j < i + len ∧ v = selectorPairVar w x j ∧ b = true := by
  induction len generalizing i with
  | zero => simp [pairSelectPrelude] at h
  | succ len ih =>
      simp only [pairSelectPrelude, List.mem_cons] at h
      rcases h with h | h
      · have hv : v = selectorPairVar w x i := by simpa using congrArg Prod.fst h
        have hb : b = true := by simpa using congrArg Prod.snd h
        exact ⟨i, by omega, by omega, hv, hb⟩
      · obtain ⟨j, hlo, hhi, hv, hb⟩ := ih (i + 1) h
        exact ⟨j, by omega, by omega, hv, hb⟩

/-- Traverse a prefix of W-selectors by answering true. -/
theorem wSelect_between
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (i j : Fin w) (hij : i.val ≤ j.val) (tail : List (Nat × Bool))
    (hnext : Run cnf w x hw hx (.selectW j) tail .poison) :
    Run cnf w x hw hx (.selectW i)
      (wSelectPrelude w x i.val (j.val - i.val) ++ tail) .poison := by
  induction h : j.val - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
      by_cases heq : i.val = j.val
      · have heqFin : i = j := Fin.ext heq
        subst i
        have hn : n = 0 := by omega
        subst n
        simpa [wSelectPrelude] using hnext
      · have hmore : i.val + 1 < w := by omega
        let i' : Fin w := ⟨i.val + 1, hmore⟩
        have hle : i'.val ≤ j.val := by dsimp [i']; omega
        have hsmaller : j.val - i'.val < n := by dsimp [i']; rw [← h]; omega
        have hchild := ih (j.val - i'.val) hsmaller i' hle rfl
        have hstep : Run cnf w x hw hx (.selectW i)
            ((selectorWVar w x i.val, true) ::
              (wSelectPrelude w x i'.val (j.val - i'.val) ++ tail)) .poison := by
          exact Run.step _ (selectorWVar w x i.val) true _ .poison _
            (by simp [query]) (by simp [next, hmore, i']) hchild
        have hlen : j.val - i.val = Nat.succ (j.val - (i.val + 1)) := by omega
        rw [← h, hlen]
        simpa [wSelectPrelude, i'] using hstep

/-- Traverse a prefix of pair selectors by answering true. -/
theorem pairSelect_between
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (i j : Fin x) (hij : i.val ≤ j.val) (tail : List (Nat × Bool))
    (hnext : Run cnf w x hw hx (.selectPair j) tail .poison) :
    Run cnf w x hw hx (.selectPair i)
      (pairSelectPrelude w x i.val (j.val - i.val) ++ tail) .poison := by
  induction h : j.val - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
      by_cases heq : i.val = j.val
      · have heqFin : i = j := Fin.ext heq
        subst i
        have hn : n = 0 := by omega
        subst n
        simpa [pairSelectPrelude] using hnext
      · have hmore : i.val + 1 < x := by omega
        let i' : Fin x := ⟨i.val + 1, hmore⟩
        have hle : i'.val ≤ j.val := by dsimp [i']; omega
        have hsmaller : j.val - i'.val < n := by dsimp [i']; rw [← h]; omega
        have hchild := ih (j.val - i'.val) hsmaller i' hle rfl
        have hstep : Run cnf w x hw hx (.selectPair i)
            ((selectorPairVar w x i.val, true) ::
              (pairSelectPrelude w x i'.val (j.val - i'.val) ++ tail)) .poison := by
          exact Run.step _ (selectorPairVar w x i.val) true _ .poison _
            (by simp [query]) (by simp [next, hmore, i']) hchild
        have hlen : j.val - i.val = Nat.succ (j.val - (i.val + 1)) := by omega
        rw [← h, hlen]
        simpa [pairSelectPrelude, i'] using hstep

def forceWTrace (w x i : Nat) : List (Nat × Bool) :=
  wSelectPrelude w x 0 i ++ [(selectorWVar w x i, false), (i, false), (i, true)]

def forcePairTrace (w x i : Nat) : List (Nat × Bool) :=
  wSelectPrelude w x 0 w ++ pairSelectPrelude w x 0 i ++
    [(selectorPairVar w x i, false), (markerZero w i, false),
      (markerZero w i, true), (markerOne w i, false), (markerOne w i, true)]

theorem forceWTrace_run (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (i : Fin w) : Run cnf w x hw hx (.selectW ⟨0, hw⟩)
      (forceWTrace w x i.val) .poison := by
  have hstop : Run cnf w x hw hx .poison [] .poison := by
    exact Run.stop .poison rfl
  have hsecond : Run cnf w x hw hx (.forceSecond i) [(i.val, true)] .poison := by
    exact Run.step _ i.val true .poison .poison [] (by simp [query]) (by simp [next]) hstop
  have hfirst : Run cnf w x hw hx (.forceFirst i)
      [(i.val, false), (i.val, true)] .poison := by
    exact Run.step _ i.val false (.forceSecond i) .poison [(i.val, true)]
      (by simp [query]) (by simp [next]) hsecond
  have hbranch : Run cnf w x hw hx (.selectW i)
      ((selectorWVar w x i.val, false) :: [(i.val, false), (i.val, true)]) .poison := by
    exact Run.step _ (selectorWVar w x i.val) false (.forceFirst i) .poison _
      (by simp [query]) (by simp [next]) hfirst
  have hroot := wSelect_between cnf w x hw hx ⟨0, hw⟩ i (Nat.zero_le _) _ hbranch
  simpa [forceWTrace] using hroot

theorem forcePairTrace_run (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (i : Fin x) : Run cnf w x hw hx (.selectW ⟨0, hw⟩)
      (forcePairTrace w x i.val) .poison := by
  let z := markerZero w i.val
  let o := markerOne w i.val
  have hs : Run cnf w x hw hx .poison [] .poison := Run.stop .poison rfl
  have h4 : Run cnf w x hw hx (.pairSecondOne i) [(o, true)] .poison := by
    exact Run.step _ o true .poison .poison [] (by simp [query, o]) (by simp [next]) hs
  have h3 : Run cnf w x hw hx (.pairFirstOne i) [(o, false), (o, true)] .poison := by
    exact Run.step _ o false (.pairSecondOne i) .poison _ (by simp [query, o]) (by simp [next]) h4
  have h2 : Run cnf w x hw hx (.pairSecondZero i)
      [(z, true), (o, false), (o, true)] .poison := by
    exact Run.step _ z true (.pairFirstOne i) .poison _ (by simp [query, z]) (by simp [next]) h3
  have h1 : Run cnf w x hw hx (.pairFirstZero i)
      [(z, false), (z, true), (o, false), (o, true)] .poison := by
    exact Run.step _ z false (.pairSecondZero i) .poison _ (by simp [query, z]) (by simp [next]) h2
  have hbranch : Run cnf w x hw hx (.selectPair i)
      ((selectorPairVar w x i.val, false) ::
        [(z, false), (z, true), (o, false), (o, true)]) .poison := by
    exact Run.step _ (selectorPairVar w x i.val) false (.pairFirstZero i) .poison _
      (by simp [query]) (by simp [next]) h1
  have hpair := pairSelect_between cnf w x hw hx ⟨0, hx⟩ i (Nat.zero_le _) _ hbranch
  have hroot := wSelect_prepend_pairRun cnf w x hw hx ⟨0, hw⟩ _ (by simpa using hpair)
  simpa [forcePairTrace, z, o, List.append_assoc] using hroot

/-- The root path selecting a W-forcing branch conflicts exactly on that
W variable; earlier selector queries cannot add another conflict. -/
theorem forceWTrace_conflict_exact (w x : Nat) (i : Fin w) (v : Nat) :
    Conflict (forceWTrace w x i.val) v ↔ v = i.val := by
  have hselector_ne : selectorWVar w x i.val ≠ i.val := by
    have hi := i.isLt
    simp [selectorWVar]
    omega
  have hselector_not_prefix :
      (selectorWVar w x i.val, true) ∉ wSelectPrelude w x 0 i.val := by
    intro hm
    obtain ⟨j, _, hj, hval, _⟩ :=
      wSelectPrelude_member w x 0 i.val (selectorWVar w x i.val) true hm
    simp only [Nat.zero_add, selectorWVar] at hj hval
    omega
  have hfalse_prefix : (v, false) ∉ wSelectPrelude w x 0 i.val := by
    intro hm
    obtain ⟨j, _, _, _, hb⟩ := wSelectPrelude_member w x 0 i.val v false hm
    cases hb
  constructor
  · rintro ⟨hfalse, htrue⟩
    have hcases : v = selectorWVar w x i.val ∨ v = i.val := by
      simpa [forceWTrace, hfalse_prefix] using hfalse
    rcases hcases with hselector | htarget
    · subst v
      have : (selectorWVar w x i.val, true) ∉ forceWTrace w x i.val := by
        simp [forceWTrace, hselector_not_prefix, hselector_ne, Ne.symm hselector_ne]
      exact False.elim (this htrue)
    · exact htarget
  · intro hv
    subst v
    constructor <;> simp [forceWTrace]

/-- The root path selecting a pair-forcing branch conflicts exactly on the
two marker variables in that pair. -/
theorem forcePairTrace_conflict_exact (w x : Nat) (hw : 0 < w)
    (i : Fin x) (v : Nat) :
    Conflict (forcePairTrace w x i.val) v ↔
      v = markerZero w i.val ∨ v = markerOne w i.val := by
  let s := selectorPairVar w x i.val
  let z := markerZero w i.val
  let o := markerOne w i.val
  have hsz : s ≠ z := by simp [s, z, selectorPairVar, markerZero]; omega
  have hso : s ≠ o := by simp [s, o, selectorPairVar, markerOne]; omega
  have hWnot : (s, true) ∉ wSelectPrelude w x 0 w := by
    intro hm
    obtain ⟨j, _, hj, hval, _⟩ := wSelectPrelude_member w x 0 w s true hm
    simp only [Nat.zero_add, s, selectorWVar, selectorPairVar] at hj hval
    omega
  have hPnot : (s, true) ∉ pairSelectPrelude w x 0 i.val := by
    intro hm
    obtain ⟨j, _, hj, hval, _⟩ := pairSelectPrelude_member w x 0 i.val s true hm
    simp only [Nat.zero_add, s, selectorPairVar] at hj hval
    omega
  have hWfalse : (v, false) ∉ wSelectPrelude w x 0 w := by
    intro hm
    obtain ⟨j, _, _, _, hb⟩ := wSelectPrelude_member w x 0 w v false hm
    cases hb
  have hPfalse : (v, false) ∉ pairSelectPrelude w x 0 i.val := by
    intro hm
    obtain ⟨j, _, _, _, hb⟩ := pairSelectPrelude_member w x 0 i.val v false hm
    cases hb
  constructor
  · rintro ⟨hfalse, htrue⟩
    have hcases : v = s ∨ v = z ∨ v = o := by
      simpa [forcePairTrace, s, z, o, hWfalse, hPfalse, or_assoc] using hfalse
    rcases hcases with hs | hz | ho
    · subst v
      have : (s, true) ∉ forcePairTrace w x i.val := by
        simpa [forcePairTrace, s, z, o, hWnot, hPnot, hsz, hso,
          Ne.symm hsz, Ne.symm hso]
      exact False.elim (this htrue)
    · exact Or.inl hz
    · exact Or.inr ho
  · rintro (hz | ho) <;> subst v <;>
      constructor <;> simp [forcePairTrace, z, o]

def StronglyBlocksPoison (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (selected : Finset Nat) : Prop :=
  ∀ trace, Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison →
    ∃ v ∈ selected, Conflict trace v

/-- The explicit forcing paths make every W variable mandatory and require
at least one selected marker from each existential pair. -/
theorem strongBlock_forces_W_and_markers
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (selected : Finset Nat) (hblock : StronglyBlocksPoison cnf w x hw hx selected) :
    (∀ v, v < w → v ∈ selected) ∧
    (∀ i : Fin x, markerZero w i.val ∈ selected ∨ markerOne w i.val ∈ selected) := by
  constructor
  · intro v hv
    let i : Fin w := ⟨v, hv⟩
    obtain ⟨u, hu, hc⟩ := hblock (forceWTrace w x v)
      (by simpa [i] using forceWTrace_run cnf w x hw hx i)
    have heq := (forceWTrace_conflict_exact w x i u).mp hc
    simpa [i, heq] using hu
  · intro i
    obtain ⟨v, hv, hc⟩ := hblock (forcePairTrace w x i.val)
      (forcePairTrace_run cnf w x hw hx i)
    rcases (forcePairTrace_conflict_exact w x hw i v).mp hc with hz | ho
    · exact Or.inl (by simpa [hz] using hv)
    · exact Or.inr (by simpa [ho] using hv)

/-- Read the existential bit opposite the selected one-marker, defaulting to
true when the one-marker is absent. -/
def selectedExistentialAssignment (w : Nat) (selected : Finset Nat) (i : Nat) : Bool :=
  if markerOne w i ∈ selected then false else true

theorem chosenVariables_subset_of_forced
    (w x : Nat) (selected : Finset Nat)
    (hW : ∀ v, v < w → v ∈ selected)
    (hMarkers : ∀ i : Fin x,
      markerZero w i.val ∈ selected ∨ markerOne w i.val ∈ selected) :
    chosenVariables w x (selectedExistentialAssignment w selected) ⊆ selected := by
  intro v hv
  simp only [chosenVariables, Finset.mem_union, Finset.mem_range, Finset.mem_image] at hv
  rcases hv with hv | ⟨i, hi, hvi⟩
  · exact hW v hv
  · subst v
    have hpair := hMarkers ⟨i, hi⟩
    by_cases hone : markerOne w i ∈ selected
    · simpa [selectedExistentialAssignment, hone, mainMarker] using hone
    · have hzero : markerZero w i ∈ selected := hpair.resolve_right hone
      simpa [selectedExistentialAssignment, hone, mainMarker] using hzero

/-- With budget at most `w+x`, every strong blocker is exactly W together
with the marker opposite a uniquely encoded bit in each marker pair. -/
theorem strongBlock_budget_forces_shape
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (selected : Finset Nat) (hblock : StronglyBlocksPoison cnf w x hw hx selected)
    (hbudget : selected.card ≤ w + x) :
    selected = chosenVariables w x (selectedExistentialAssignment w selected) := by
  obtain ⟨hW, hMarkers⟩ := strongBlock_forces_W_and_markers cnf w x hw hx selected hblock
  have hsubset := chosenVariables_subset_of_forced w x selected hW hMarkers
  have hcard : selected.card ≤
      (chosenVariables w x (selectedExistentialAssignment w selected)).card := by
    rw [chosenVariables_card]
    exact hbudget
  exact (Finset.eq_of_subset_of_card_le hsubset hcard).symm

#print axioms forceWTrace_run
#print axioms forcePairTrace_run
#print axioms forceWTrace_conflict_exact
#print axioms forcePairTrace_conflict_exact
#print axioms strongBlock_forces_W_and_markers
#print axioms chosenVariables_subset_of_forced
#print axioms strongBlock_budget_forces_shape

end QueryDAG.ExplicitReductionDAG


set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

theorem chosenVariables_contains_all_W (w x v : Nat) (a₀ : Nat → Bool)
    (hv : v < w) : v ∈ chosenVariables w x a₀ := by
  unfold chosenVariables
  exact Finset.mem_union_left _ (Finset.mem_range.mpr hv)

theorem chosenVariables_contains_opposite_marker (w x : Nat) (a₀ : Nat → Bool)
    (i : Nat) (hi : i < x) :
    mainMarker w i (!a₀ i) ∈ chosenVariables w x a₀ := by
  unfold chosenVariables
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_range.mpr hi, rfl⟩

theorem chosenVariables_excludes_own_marker (w x : Nat) (a₀ : Nat → Bool)
    (i : Nat) (hi : i < x) :
    mainMarker w i (a₀ i) ∉ chosenVariables w x a₀ := by
  intro hmem
  simp only [chosenVariables, Finset.mem_union, Finset.mem_range,
    Finset.mem_image] at hmem
  rcases hmem with hsmall | ⟨j, hj, heq⟩
  · have hge : w ≤ mainMarker w i (a₀ i) := by
      cases h : a₀ i <;> simp [mainMarker, markerZero, markerOne, h] <;> omega
    omega
  · obtain ⟨hji, hbit⟩ := mainMarker_injective w j i (!a₀ j) (a₀ i) heq
    subst j
    cases h : a₀ i <;> simp [h] at hbit

theorem conflict_append_left {pre suffix : List (Nat × Bool)} {v : Nat}
    (h : Conflict pre v) : Conflict (pre ++ suffix) v := by
  exact ⟨List.mem_append.mpr (Or.inl h.1), List.mem_append.mpr (Or.inl h.2)⟩

theorem conflict_append_right {pre suffix : List (Nat × Bool)} {v : Nat}
    (h : Conflict suffix v) : Conflict (pre ++ suffix) v := by
  exact ⟨List.mem_append.mpr (Or.inr h.1), List.mem_append.mpr (Or.inr h.2)⟩

/-- An actual selector-root poison run that is conflict-free on the selected
W variables and opposite markers yields a satisfying assignment agreeing
with the prescribed assignment on every existential variable. -/
theorem selected_root_poison_soundness
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (a₀ : Nat → Bool)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w)
    (trace : List (Nat × Bool))
    (hRun : Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison)
    (hNoConflict : ∀ v, v ∈ chosenVariables w x a₀ → ¬ Conflict trace v) :
    ∃ a : Nat → Bool, cnfSatisfied a cnf = true ∧
      ∀ i, i < x → a i = a₀ i := by
  classical
  let selected := chosenVariables w x a₀
  have hW : ∀ v, v < w → v ∈ selected := by
    intro v hv
    exact chosenVariables_contains_all_W w x v a₀ hv
  have hMarkerHit : ∀ i : Fin x,
      markerZero w i.val ∈ selected ∨ markerOne w i.val ∈ selected := by
    intro i
    have hmem := chosenVariables_contains_opposite_marker w x a₀ i.val i.isLt
    cases h : a₀ i.val
    · exact Or.inr (by
        simpa [selected, mainMarker, markerOne, markerZero, h] using hmem)
    · exact Or.inl (by
        simpa [selected, mainMarker, markerZero, markerOne, h] using hmem)
  rcases rootSelector_poison_decomp cnf w x hw hx ⟨0, hw⟩ trace hRun with
    hforce | hrest
  · rcases hforce with ⟨pre, j, suffix, htrace, hforceRun⟩
    have hconfSuffix : Conflict suffix j.val :=
      (forceFirst_conflict_exact cnf w x hw hx j suffix hforceRun j.val).2 rfl
    have hconfTrace : Conflict trace j.val := by
      rw [htrace]
      exact conflict_append_right hconfSuffix
    have hj : j.val < w := j.isLt
    exact False.elim (hNoConflict j.val (hW j.val hj) hconfTrace)
  · rcases hrest with hpair | hmain
    · rcases hpair with ⟨pre, j, suffix, htrace, hpairRun⟩
      have hpairConf := pairFirstZero_conflict_exact cnf w x hw hx j suffix hpairRun
      have hzero : Conflict suffix (markerZero w j.val) :=
        (hpairConf (markerZero w j.val)).2 (Or.inl rfl)
      have hone : Conflict suffix (markerOne w j.val) :=
        (hpairConf (markerOne w j.val)).2 (Or.inr rfl)
      have hchosen := chosenVariables_contains_opposite_marker w x a₀ j.val j.isLt
      have hmarker : markerZero w j.val ∈ selected ∨ markerOne w j.val ∈ selected := by
        cases h : a₀ j.val
        · exact Or.inr (by
            simpa [selected, mainMarker, markerOne, markerZero, h] using hchosen)
        · exact Or.inl (by
            simpa [selected, mainMarker, markerZero, markerOne, h] using hchosen)
      rcases hmarker with hz | ho
      · have hconfTrace : Conflict trace (markerZero w j.val) := by
          rw [htrace]
          exact conflict_append_right hzero
        exact False.elim (hNoConflict _ hz hconfTrace)
      · have hconfTrace : Conflict trace (markerOne w j.val) := by
          rw [htrace]
          exact conflict_append_right hone
        exact False.elim (hNoConflict _ ho hconfTrace)
    · rcases hmain with ⟨pre, suffix, htrace, hmainRun⟩
      have hNoConflictSuffix : ∀ v, v ∈ selected → ¬ Conflict suffix v := by
        intro v hv hconf
        apply hNoConflict v hv
        rw [htrace]
        exact conflict_append_right hconf
      have hmainSat := mainPoison_satisfiable_from_consistent_trace
        cnf w x hw hx selected suffix hvars hmainRun hNoConflictSuffix hW
      have hmainAgree := mainPath_x_matches_single_selected_marker
        cnf w x hw hx selected suffix hmainRun hNoConflictSuffix
        (fun i => by omega) hW hMarkerHit
      refine ⟨traceAssignment suffix, hmainSat.1, ?_⟩
      intro i hi
      rcases hmainAgree ⟨i, hi⟩ with hfalse | htrue
      · cases hbit : a₀ i
        · exact hfalse.1
        · have hown := chosenVariables_excludes_own_marker w x a₀ i hi
          simp [mainMarker, markerOne, hbit] at hown
          exact False.elim (hown hfalse.2)
      · cases hbit : a₀ i
        · have hown := chosenVariables_excludes_own_marker w x a₀ i hi
          simp [mainMarker, markerZero, hbit] at hown
          exact False.elim (hown htrue.2)
        · exact htrue.1

#print axioms chosenVariables_contains_all_W
#print axioms chosenVariables_contains_opposite_marker
#print axioms chosenVariables_excludes_own_marker
#print axioms selected_root_poison_soundness

end QueryDAG.ExplicitReductionDAG
set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

/-- The injective node encoding bounds the explicit graph size. -/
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

/-- Every possible query label is bounded under `x ≤ w` and the CNF-variable bound. -/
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
          obtain ⟨clause, rest, tail, hc, hl⟩ :=
            queryLiteral_shape cnf i j lit hqLit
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

/-- Combine finite existential and universal words; variables outside `w`
are assigned false. -/
def mergeFiniteAssignments (w x : Nat) (hxw : x ≤ w)
    (ex : Fin x → Bool) (univ : Fin (w - x) → Bool) (i : Nat) : Bool :=
  if hx : i < x then ex ⟨i, hx⟩
  else if hw : i < w then univ ⟨i - x, by omega⟩ else false

theorem clauseSatisfied_congr (a b : Nat → Bool) (clause : List Literal)
    (h : ∀ lit ∈ clause, a lit.1 = b lit.1) :
    clauseSatisfied a clause = clauseSatisfied b clause := by
  induction clause with
  | nil => rfl
  | cons lit tail ih =>
      have hhead := h lit (by simp)
      have htail : ∀ l ∈ tail, a l.1 = b l.1 := by
        intro l hl
        exact h l (by simp [hl])
      simp [clauseSatisfied, literalSatisfied, hhead, ih htail]

theorem cnfSatisfied_congr_on_bounded (a b : Nat → Bool) (cnf : CNF) (w : Nat)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w)
    (hagrees : ∀ i, i < w → a i = b i) :
    cnfSatisfied a cnf = cnfSatisfied b cnf := by
  induction cnf with
  | nil => rfl
  | cons clause rest ih =>
      have hclause : clauseSatisfied a clause = clauseSatisfied b clause := by
        apply clauseSatisfied_congr
        intro lit hlit
        exact hagrees lit.1 (hvars clause (by simp) lit hlit)
      have hrest : ∀ clause, clause ∈ rest → ∀ lit, lit ∈ clause → lit.1 < w := by
        intro c hc lit hlit
        exact hvars c (by simp [hc]) lit hlit
      simp [cnfSatisfied, hclause, ih hrest]

end QueryDAG.ExplicitReductionDAG
set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

def gridBand (cnf : CNF) : Nat :=
  (cnf.length + 1) * (maxWidth cnf + 1) + 3

def mainBase (cnf : CNF) (x : Nat) : Nat := gridBand cnf + 3 + 3 * x
def pairBase (cnf : CNF) (x : Nat) : Nat := mainBase cnf x + 1
def wBase (cnf : CNF) (w x : Nat) : Nat := pairBase cnf x + x + 2

def acyclicRank (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    Graph cnf w x → Nat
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
set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker


