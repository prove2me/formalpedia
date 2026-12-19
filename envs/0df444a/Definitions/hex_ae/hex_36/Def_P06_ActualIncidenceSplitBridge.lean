-- Prove2me | Definitions.hex_ae.hex_36.Def_P06_ActualIncidenceSplitBridge
-- name    : P06_ActualIncidenceSplitBridge
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T16:58:42.907495+00:00
-- url     : https://prove2.me/theorems/ae36404f-a8dd-5f27-9278-37cb901a8520
-- title:
--   Actual incidence split semantic bridge model
-- statement:
--   Self-contained variable/clause side maps, occurrence-preserving projections into the public LeftCNFClause, RightCNFClause, and SeparatorCNFClause structures, restrict/glue maps, and the statement of the semantic equivalence. The model includes checked examples for separator clauses touching both sides, isolated variables, empty clauses, duplicate clause IDs, and port restriction/glue. It imposes no forbidden-cross-incidence condition on separator clauses.
-- source:
--   P06 local construction of a faithful split from literal-occurrence incidence partitions.

import Definitions.hex_f2.hex_56.Def_P06_ExactAndSplitEndpointBoundStatement

namespace TreewidthEncoding.ActualIncidenceSplit

open TreewidthEncoding

inductive Side where
  | left | separator | right
  deriving DecidableEq, Repr

variable {V C : Type*}

def VarSide (V : Type*) := V → Side
def ClauseSide (C : Type*) := C → Side

abbrev L (vs : VarSide V) := {v : V // vs v = .left}
abbrev S (vs : VarSide V) := {v : V // vs v = .separator}
abbrev R (vs : VarSide V) := {v : V // vs v = .right}
abbrev CL (cs : ClauseSide C) := {c : C // cs c = .left}
abbrev CS (cs : ClauseSide C) := {c : C // cs c = .separator}
abbrev CR (cs : ClauseSide C) := {c : C // cs c = .right}

def Incidence (clauses : C → List (V × Bool)) (c : C) (v : V) : Prop :=
  ∃ b, (v, b) ∈ clauses c

/-- Only left clauses exclude right variables, and vice versa. Separator
clauses can be incident with variables on both sides. -/
def ValidSides (vs : VarSide V) (cs : ClauseSide C)
    (clauses : C → List (V × Bool)) : Prop :=
  (∀ c, cs c = .left → ∀ v, Incidence clauses c v → vs v ≠ .right) ∧
  (∀ c, cs c = .right → ∀ v, Incidence clauses c v → vs v ≠ .left)

def project (vs : VarSide V) (part : Side) (clause : List (V × Bool)) :
    List ({v : V // vs v = part} × Bool) :=
  clause.filterMap fun lit =>
    if h : vs lit.1 = part then some (⟨lit.1, h⟩, lit.2) else none

def toLeftClause (vs : VarSide V) (clause : List (V × Bool)) :
    LeftCNFClause (L vs) (S vs) :=
  ⟨project vs .left clause, project vs .separator clause⟩
def toRightClause (vs : VarSide V) (clause : List (V × Bool)) :
    RightCNFClause (R vs) (S vs) :=
  ⟨project vs .right clause, project vs .separator clause⟩
def toSeparatorClause (vs : VarSide V) (clause : List (V × Bool)) :
    SeparatorCNFClause (L vs) (R vs) (S vs) :=
  ⟨project vs .left clause, project vs .right clause, project vs .separator clause⟩

def leftMap (vs : VarSide V) (cs : ClauseSide C)
    (clauses : C → List (V × Bool)) : CL cs → LeftCNFClause (L vs) (S vs) :=
  fun c => toLeftClause vs (clauses c.1)
def rightMap (vs : VarSide V) (cs : ClauseSide C)
    (clauses : C → List (V × Bool)) : CR cs → RightCNFClause (R vs) (S vs) :=
  fun c => toRightClause vs (clauses c.1)
def separatorMap (vs : VarSide V) (cs : ClauseSide C)
    (clauses : C → List (V × Bool)) : CS cs → SeparatorCNFClause (L vs) (R vs) (S vs) :=
  fun c => toSeparatorClause vs (clauses c.1)

def glue (vs : VarSide V) (l : L vs → Bool) (s : S vs → Bool)
    (r : R vs → Bool) (v : V) : Bool :=
  if h : vs v = .left then l ⟨v, h⟩
  else if h : vs v = .separator then s ⟨v, h⟩
  else r ⟨v, by cases hv : vs v <;> simp_all⟩

def restrictLeft (vs : VarSide V) (a : V → Bool) : L vs → Bool := fun v => a v.1
def restrictSep (vs : VarSide V) (a : V → Bool) : S vs → Bool := fun v => a v.1
def restrictRight (vs : VarSide V) (a : V → Bool) : R vs → Bool := fun v => a v.1

theorem glue_restrict (vs : VarSide V) (a : V → Bool) :
    glue vs (restrictLeft vs a) (restrictSep vs a) (restrictRight vs a) = a := by
  funext v
  cases h : vs v <;> simp [glue, restrictLeft, restrictSep, restrictRight, h]

theorem restrict_glue_left (vs : VarSide V) (l : L vs → Bool)
    (s : S vs → Bool) (r : R vs → Bool) :
    restrictLeft vs (glue vs l s r) = l := by
  funext v
  simp [restrictLeft, glue, v.2]
theorem restrict_glue_sep (vs : VarSide V) (l : L vs → Bool)
    (s : S vs → Bool) (r : R vs → Bool) :
    restrictSep vs (glue vs l s r) = s := by
  funext v
  simp [restrictSep, glue, v.2]
theorem restrict_glue_right (vs : VarSide V) (l : L vs → Bool)
    (s : S vs → Bool) (r : R vs → Bool) :
    restrictRight vs (glue vs l s r) = r := by
  funext v
  simp [restrictRight, glue, v.2]

theorem project_sat_iff (vs : VarSide V) (part : Side)
    (clause : List (V × Bool)) (a : {v : V // vs v = part} → Bool) :
    clauseSatisfied a (project vs part clause) ↔
      ∃ v : {v : V // vs v = part}, ∃ b, (v.1, b) ∈ clause ∧ a v = b := by
  classical
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hval⟩
    rcases List.mem_filterMap.mp hmem with ⟨⟨w, b'⟩, hw, hmap⟩
    by_cases hs : vs w = part
    · simp [hs] at hmap
      rcases hmap with ⟨hv, hb⟩
      cases hv
      subst b'
      exact ⟨⟨w, hs⟩, b, hw, hval⟩
    · simp [hs] at hmap
  · rintro ⟨v, b, hmem, hval⟩
    refine ⟨(v, b), List.mem_filterMap.mpr ?_, hval⟩
    exact ⟨(v.1, b), hmem, by simp [v.2]⟩

theorem original_clause_iff_three_parts (vs : VarSide V)
    (l : L vs → Bool) (s : S vs → Bool) (r : R vs → Bool)
    (clause : List (V × Bool)) :
    clauseSatisfied (glue vs l s r) clause ↔
      clauseSatisfied l (project vs .left clause) ∨
        clauseSatisfied s (project vs .separator clause) ∨
          clauseSatisfied r (project vs .right clause) := by
  rw [project_sat_iff, project_sat_iff, project_sat_iff]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hval⟩
    cases hside : vs v with
    | left => exact Or.inl ⟨⟨v, hside⟩, b, hmem, by simpa [glue, hside] using hval⟩
    | separator => exact Or.inr (Or.inl ⟨⟨v, hside⟩, b, hmem, by simpa [glue, hside] using hval⟩)
    | right => exact Or.inr (Or.inr ⟨⟨v, hside⟩, b, hmem, by simpa [glue, hside] using hval⟩)
  · rintro (⟨v, b, hmem, hval⟩ | ⟨v, b, hmem, hval⟩ | ⟨v, b, hmem, hval⟩)
    · exact ⟨(v.1, b), hmem, by simpa [glue, v.2] using hval⟩
    · exact ⟨(v.1, b), hmem, by simpa [glue, v.2] using hval⟩
    · exact ⟨(v.1, b), hmem, by simpa [glue, v.2] using hval⟩

theorem left_clause_iff_two_parts (vs : VarSide V)
    (l : L vs → Bool) (s : S vs → Bool) (r : R vs → Bool)
    (clause : List (V × Bool))
    (hNoRight : ∀ v, (∃ b, (v, b) ∈ clause) → vs v ≠ .right) :
    clauseSatisfied (glue vs l s r) clause ↔
      clauseSatisfied l (project vs .left clause) ∨
        clauseSatisfied s (project vs .separator clause) := by
  rw [original_clause_iff_three_parts]
  constructor
  · rintro (hl | hs | hr)
    · exact Or.inl hl
    · exact Or.inr hs
    · rcases (project_sat_iff vs .right clause r).mp hr with ⟨v, b, hmem, _⟩
      exact (hNoRight v ⟨b, hmem⟩ v.2).elim
  · rintro (hl | hs)
    · exact Or.inl hl
    · exact Or.inr (Or.inl hs)

theorem right_clause_iff_two_parts (vs : VarSide V)
    (l : L vs → Bool) (s : S vs → Bool) (r : R vs → Bool)
    (clause : List (V × Bool))
    (hNoLeft : ∀ v, (∃ b, (v, b) ∈ clause) → vs v ≠ .left) :
    clauseSatisfied (glue vs l s r) clause ↔
      clauseSatisfied r (project vs .right clause) ∨
        clauseSatisfied s (project vs .separator clause) := by
  rw [original_clause_iff_three_parts]
  constructor
  · rintro (hl | hs | hr)
    · rcases (project_sat_iff vs .left clause l).mp hl with ⟨v, b, hmem, _⟩
      exact (hNoLeft v ⟨b, hmem⟩ v.2).elim
    · exact Or.inr hs
    · exact Or.inl hr
  · rintro (hr | hs)
    · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl hs)

def IncidenceSplitStatement (vs : VarSide V) (cs : ClauseSide C)
    (clauses : C → List (V × Bool)) (hvalid : ValidSides vs cs clauses)
    (l : L vs → Bool) (r : R vs → Bool) : Prop :=
  splitCNFSat (leftMap vs cs clauses) (rightMap vs cs clauses)
      (separatorMap vs cs clauses) l r ↔
    ∃ a : V → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
      restrictLeft vs a = l ∧ restrictRight vs a = r

/-- Boundary data: separate clause IDs retain identical occurrence lists, the
separator occurrence touches both sides, vertex 3 is isolated, and clause 2
is empty. -/
private def sampleVS : VarSide (Fin 4) := fun v =>
  if v.val = 0 then .left else if v.val = 1 then .separator else .right
private def sampleCS : ClauseSide (Fin 4) := fun _ => .separator
private def sampleClauses (c : Fin 4) : List (Fin 4 × Bool) :=
  if c.val < 2 then [(0, true), (1, false), (2, true)] else []
example : ValidSides sampleVS sampleCS sampleClauses := by
  constructor <;> simp [sampleCS]
example : sampleClauses (0 : Fin 4) = sampleClauses (1 : Fin 4) := rfl
example : Incidence sampleClauses (0 : Fin 4) (0 : Fin 4) := ⟨true, by simp [sampleClauses]⟩
example : Incidence sampleClauses (0 : Fin 4) (2 : Fin 4) := ⟨true, by simp [sampleClauses]⟩
example : ∀ c : Fin 4, ¬ Incidence sampleClauses c (3 : Fin 4) := by
  intro c ⟨b, hb⟩
  simp [sampleClauses] at hb
example : sampleClauses (2 : Fin 4) = [] := rfl
example (l : L sampleVS → Bool) (s : S sampleVS → Bool) (r : R sampleVS → Bool) :
    restrictLeft sampleVS (glue sampleVS l s r) = l ∧
      restrictRight sampleVS (glue sampleVS l s r) = r :=
  ⟨restrict_glue_left sampleVS l s r, restrict_glue_right sampleVS l s r⟩

end TreewidthEncoding.ActualIncidenceSplit


