-- Prove2me | Definitions.hex_ce.hex_3a.Def_P06_ActualIncidenceTreeSplit
-- name    : P06_ActualIncidenceTreeSplit
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:38:13.388126+00:00
-- url     : https://prove2.me/theorems/ce3a4744-2e78-543f-b7b8-711073a05b43
-- title:
--   Actual signed-occurrence incidence graph and tree-split contract
-- statement:
--   Defines the occurrence graph, graph separators, their variable/clause side maps, the derived ValidSides property, the separator-to-CNF semantic equivalence, and the contract for arbitrary finite incidence-graph tree decompositions. Includes boundary examples with an empty clause, an isolated variable, and a separator clause incident to both outside sides.
-- source:
--   Composition of the public actual-incidence semantic model with the public finite-graph tree-decomposition separator source; no pair-width lower-bound claim is made.

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Definitions.hex_ae.hex_36.Def_P06_ActualIncidenceSplitBridge
import Definitions.hex_99.hex_d6.Def_P06_GTreeBalancedSeparatorModel
import Theorems.hex_b0.hex_ee.Thm_P06_GTreeBalancedSeparator

set_option autoImplicit false

namespace TreewidthEncoding.ActualIncidenceSplit

noncomputable instance separatorVariablesFintype {V : Type*} [Fintype V]
    (vs : VarSide V) : Fintype (S vs) := by
  classical
  exact Fintype.ofFinite _

noncomputable instance separatorClausesFintype {C : Type*} [Fintype C]
    (cs : ClauseSide C) : Fintype (CS cs) := by
  classical
  exact Fintype.ofFinite _

open TreewidthEncoding

/-- The actual signed-occurrence incidence graph: variable and clause IDs are
represented by disjoint sum constructors, and an edge is exactly an occurrence. -/
def occurrenceAdj {V C : Type*} (clauses : C → List (V × Bool)) :
    (V ⊕ C) → (V ⊕ C) → Prop
  | .inl v, .inr c => Incidence clauses c v
  | .inr c, .inl v => Incidence clauses c v
  | _, _ => False

def occurrenceGraph {V C : Type*} (clauses : C → List (V × Bool)) :
    SimpleGraph (V ⊕ C) where
  Adj := occurrenceAdj clauses
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> exact h
  loopless := by
    constructor
    intro x
    cases x <;> simp [occurrenceAdj]

/-- A separator of the occurrence graph, with its usual no-cross-edge
condition. The parts form a disjoint cover; separator vertices are retained. -/
def GraphSeparator {V C : Type*} [Fintype V] [Fintype C]
    (clauses : C → List (V × Bool))
    (left separator right : Finset (V ⊕ C)) : Prop :=
  Disjoint left separator ∧ Disjoint left right ∧ Disjoint separator right ∧
    (∀ x, x ∈ left ∨ x ∈ separator ∨ x ∈ right) ∧
    (∀ x ∈ left, ∀ y ∈ right, ¬ (occurrenceGraph clauses).Adj x y)

/-- Assign each actual graph vertex to its part. -/
noncomputable def graphSide {V C : Type*} (left separator : Finset (V ⊕ C))
    (x : V ⊕ C) : Side := by
  classical
  exact if x ∈ left then .left else if x ∈ separator then .separator else .right

noncomputable def graphVarSide {V C : Type*} (left separator : Finset (V ⊕ C)) : VarSide V :=
  fun v => graphSide left separator (Sum.inl v)

noncomputable def graphClauseSide {V C : Type*} (left separator : Finset (V ⊕ C)) : ClauseSide C :=
  fun c => graphSide left separator (Sum.inr c)

theorem graphSide_left_mem {V C : Type*} [Fintype V] [Fintype C]
    {left separator : Finset (V ⊕ C)}
    {x : V ⊕ C} (h : graphSide left separator x = .left) : x ∈ left := by
  classical
  by_cases hx : x ∈ left
  · simpa [graphSide, hx] using hx
  · have hFalse : False := by
      by_cases hxS : x ∈ separator <;> simp [graphSide, hx, hxS] at h
    exact False.elim hFalse

theorem graphSide_separator_mem {V C : Type*} [Fintype V] [Fintype C]
    {left separator : Finset (V ⊕ C)}
    {x : V ⊕ C}
    (h : graphSide left separator x = .separator) : x ∈ separator := by
  classical
  by_cases hxL : x ∈ left
  · have hxS : x ∈ separator := by
      by_contra hxS
      simp [graphSide, hxL, hxS] at h
    exact hxS
  · by_cases hxS : x ∈ separator
    · simpa [graphSide, hxL, hxS] using hxS
    · simp [graphSide, hxL, hxS] at h

theorem graphSide_right_mem {V C : Type*} [Fintype V] [Fintype C]
    {left separator right : Finset (V ⊕ C)}
    (hCover : ∀ x, x ∈ left ∨ x ∈ separator ∨ x ∈ right)

    {x : V ⊕ C} (h : graphSide left separator x = .right) : x ∈ right := by
  classical
  have hxL : x ∉ left := by
    intro hx
    simp [graphSide, hx] at h
  have hxS : x ∉ separator := by
    intro hx
    simp [graphSide, hxL, hx] at h
  rcases hCover x with hx | hx | hx
  · exact (hxL hx).elim
  · exact (hxS hx).elim
  · exact hx

/-- Actual incidence sides are valid whenever induced by a genuine graph
separator. In particular a separator clause may have neighbors in both
outside parts; only a clause placed wholly on one side is constrained. -/
theorem validSides_of_graphSeparator {V C : Type*}
    [Fintype V] [Fintype C] (clauses : C → List (V × Bool))
    (left separator right : Finset (V ⊕ C))
    (hsep : GraphSeparator clauses left separator right) :
    ValidSides (graphVarSide left separator) (graphClauseSide left separator) clauses := by
  classical
  rcases hsep with ⟨hLS, hLR, hSR, hCover, hNoCross⟩
  constructor
  · intro c hc v hInc
    intro hvRight
    have hcLeft : Sum.inr c ∈ left := graphSide_left_mem hc
    have hvRightMem := graphSide_right_mem hCover hvRight
    have hAdj : (occurrenceGraph clauses).Adj (Sum.inl v) (Sum.inr c) := by
      exact hInc
    have hCross := hNoCross (Sum.inr c) hcLeft (Sum.inl v) hvRightMem
    exact hCross (by simpa using hAdj.symm)
  · intro c hc v hInc
    intro hvLeft
    have hcRight := graphSide_right_mem hCover hc
    have hvLeftMem : Sum.inl v ∈ left := graphSide_left_mem hvLeft
    have hAdj : (occurrenceGraph clauses).Adj (Sum.inl v) (Sum.inr c) := hInc
    have hCross := hNoCross (Sum.inl v) hvLeftMem (Sum.inr c) hcRight
    exact hCross hAdj

/-- The variable and clause vertices classified as separator nodes are
disjoint subfamilies of the actual bag, so their combined cardinality is
bounded by its bag size. -/
theorem separatorVariableClauseCount_le_bag {V C : Type*}
    [Fintype V] [Fintype C] (left separator : Finset (V ⊕ C)) :
    Fintype.card (S (graphVarSide left separator)) +
      Fintype.card (CS (graphClauseSide left separator)) ≤ separator.card := by
  classical
  let vs := graphVarSide left separator
  let cs := graphClauseSide left separator
  let f : S vs ⊕ CS cs → {x : V ⊕ C // x ∈ separator} := fun z =>
    match z with
    | Sum.inl v => ⟨Sum.inl v.1, graphSide_separator_mem v.2⟩
    | Sum.inr c => ⟨Sum.inr c.1, graphSide_separator_mem c.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        exact Subtype.ext (Sum.inl.inj hval)
      | inr b => cases hval
    | inr a =>
      cases b with
      | inl b => cases hval
      | inr b =>
        apply congrArg Sum.inr
        exact Subtype.ext (Sum.inr.inj hval)
  calc
    Fintype.card (S vs) + Fintype.card (CS cs) =
        Fintype.card (S vs ⊕ CS cs) := by simp
    _ ≤ Fintype.card {x : V ⊕ C // x ∈ separator} :=
      Fintype.card_le_of_injective f hf
    _ = separator.card := by simp

/-- Semantic consequence for the actual occurrence lists: a graph separator
produces the precise `ValidSides` hypothesis needed by the split-CNF bridge. -/
theorem graphSeparator_incidence_split_iff {V C : Type*} [Fintype V] [Fintype C]
    (clauses : C → List (V × Bool)) (left separator right : Finset (V ⊕ C))
    (hsep : GraphSeparator clauses left separator right)
    (l : L (graphVarSide left separator) → Bool)
    (r : R (graphVarSide left separator) → Bool) :
    splitCNFSat
      (leftMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
      (rightMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
      (separatorMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
      l r ↔
    ∃ a : V → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
      restrictLeft (graphVarSide left separator) a = l ∧
      restrictRight (graphVarSide left separator) a = r := by
  let vs := graphVarSide left separator
  let cs := graphClauseSide left separator
  have hvalid := validSides_of_graphSeparator clauses left separator right hsep
  classical
  constructor
  · rintro ⟨s, hleft, hright, hsepClauses⟩
    refine ⟨glue vs l s r, ?_, ?_, ?_⟩
    · intro c
      cases hc : cs c with
      | left =>
        have hNoRight : ∀ v, Incidence clauses c v → vs v ≠ .right := hvalid.1 c hc
        have hNoRight' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .right := by
          intro v hv
          exact hNoRight v hv
        have hpart := hleft ⟨c, hc⟩
        exact (left_clause_iff_two_parts vs l s r (clauses c) hNoRight').mpr
          (by simpa [leftMap, toLeftClause] using hpart)
      | right =>
        have hNoLeft : ∀ v, Incidence clauses c v → vs v ≠ .left := hvalid.2 c hc
        have hNoLeft' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .left := by
          intro v hv
          exact hNoLeft v hv
        have hpart := hright ⟨c, hc⟩
        exact (right_clause_iff_two_parts vs l s r (clauses c) hNoLeft').mpr
          (by simpa [rightMap, toRightClause] using hpart)
      | separator =>
        have hparts := hsepClauses ⟨c, hc⟩
        have hparts' :
            clauseSatisfied s (project vs .separator (clauses c)) ∨
              clauseSatisfied l (project vs .left (clauses c)) ∨
                clauseSatisfied r (project vs .right (clauses c)) := by
          simpa [separatorMap, toSeparatorClause, separatorClausesSatOnS,
            separatorClausesSatOnL, separatorClausesSatOnR] using hparts
        rcases hparts' with hs | hl | hr
        · exact (original_clause_iff_three_parts vs l s r (clauses c)).mpr
            (Or.inr (Or.inl hs))
        · exact (original_clause_iff_three_parts vs l s r (clauses c)).mpr
            (Or.inl hl)
        · exact (original_clause_iff_three_parts vs l s r (clauses c)).mpr
            (Or.inr (Or.inr hr))
    · exact restrict_glue_left vs l s r
    · exact restrict_glue_right vs l s r
  · rintro ⟨a, hsat, hleft, hright⟩
    have hglue : glue vs l (restrictSep vs a) r = a := by
      funext v
      cases hv : vs v with
      | left =>
        have h := congrFun hleft ⟨v, hv⟩
        simpa [restrictLeft, glue, hv] using h.symm
      | separator => simp [glue, restrictSep, hv]
      | right =>
        have h := congrFun hright ⟨v, hv⟩
        simpa [restrictRight, glue, hv] using h.symm
    refine ⟨restrictSep vs a, ?_, ?_, ?_⟩
    · intro csub
      rcases csub with ⟨c, hc⟩
      cases hcs : cs c with
      | left =>
        have hNoRight : ∀ v, Incidence clauses c v → vs v ≠ .right := hvalid.1 c hcs
        have hNoRight' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .right := by
          intro v hv
          exact hNoRight v hv
        exact (left_clause_iff_two_parts vs l (restrictSep vs a) r
          (clauses c) hNoRight').mp (by simpa [hglue] using hsat c)
      | separator =>
        change graphClauseSide left separator c = .separator at hcs
        rw [hcs] at hc
        cases hc
      | right =>
        change graphClauseSide left separator c = .right at hcs
        rw [hcs] at hc
        cases hc
    · intro csub
      rcases csub with ⟨c, hc⟩
      cases hcs : cs c with
      | right =>
        have hNoLeft : ∀ v, Incidence clauses c v → vs v ≠ .left := hvalid.2 c hcs
        have hNoLeft' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .left := by
          intro v hv
          exact hNoLeft v hv
        exact (right_clause_iff_two_parts vs l (restrictSep vs a) r
          (clauses c) hNoLeft').mp (by simpa [hglue] using hsat c)
      | left =>
        change graphClauseSide left separator c = .left at hcs
        rw [hcs] at hc
        cases hc
      | separator =>
        change graphClauseSide left separator c = .separator at hcs
        rw [hcs] at hc
        cases hc
    · intro csub
      rcases csub with ⟨c, hc⟩
      cases hcs : cs c with
      | separator =>
        have hthree := (original_clause_iff_three_parts vs l (restrictSep vs a) r
          (clauses c)).mp (by simpa [hglue] using hsat c)
        rcases hthree with hl | hs | hr
        · exact Or.inr (Or.inl hl)
        · exact Or.inl hs
        · exact Or.inr (Or.inr hr)
      | left =>
        change graphClauseSide left separator c = .left at hcs
        rw [hcs] at hc
        cases hc
      | right =>
        change graphClauseSide left separator c = .right at hcs
        rw [hcs] at hc
        cases hc

/-- An arbitrary finite tree decomposition of the true incidence graph yields
a separator satisfying the component/bag boundary clauses of the balanced
separator theorem. No semantic validity is assumed: it follows from actual
occurrence adjacency. -/
theorem treeDecomposition_graphSeparator {V C T : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype T] [DecidableEq T]
    (clauses : C → List (V × Bool))
    (D : TreewidthEncoding.FiniteTreeDecomposition (occurrenceGraph clauses) T) :
    ∃ root : T, ∃ left separator right : Finset (V ⊕ C),
      GraphSeparator clauses left separator right ∧
      ValidSides (graphVarSide left separator) (graphClauseSide left separator) clauses ∧
      separator = D.bags root ∧
      3 * left.card ≤ 2 * Fintype.card (V ⊕ C) ∧
      3 * right.card ≤ 2 * Fintype.card (V ⊕ C) ∧
      separator.card ≤ D.width + 1 ∧
      Fintype.card (S (graphVarSide left separator)) +
        Fintype.card (CS (graphClauseSide left separator)) ≤ D.width + 1 := by
  classical
  obtain ⟨root, left, right, hLS, hLR, hSR, hUnion, hNoCross,
      hLeftBound, hRightBound, hBagBound⟩ :=
    _root_.P06_GTreeBalancedSeparator (occurrenceGraph clauses) D
  let separator := D.bags root
  have hCover : ∀ x, x ∈ left ∨ x ∈ separator ∨ x ∈ right := by
    intro x
    have hx : x ∈ left ∪ separator ∪ right := by
      rw [hUnion]
      simp
    rcases Finset.mem_union.mp hx with hleftbag | hright
    · rcases Finset.mem_union.mp hleftbag with hleft | hseparator
      · exact Or.inl hleft
      · exact Or.inr (Or.inl hseparator)
    · exact Or.inr (Or.inr hright)
  have hCost := separatorVariableClauseCount_le_bag left separator
  have hsep : GraphSeparator clauses left separator right :=
    ⟨hLS, hLR, hSR, hCover, hNoCross⟩
  have hvalid := validSides_of_graphSeparator clauses left separator right hsep
  refine ⟨root, left, separator, right, hsep, hvalid, rfl, hLeftBound, hRightBound,
    hBagBound, ?_⟩
  · calc
      _ ≤ separator.card := hCost
      _ = (D.bags root).card := by rfl
      _ ≤ D.width + 1 := hBagBound

/-- Applying a genuine incidence-graph tree decomposition gives an actual
split-CNF semantic equivalence, with balanced sides and separator bag-width
bounds inherited from the decomposition. -/
theorem treeDecomposition_incidence_split_iff {V C T : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype T] [DecidableEq T]
    (clauses : C → List (V × Bool))
    (D : TreewidthEncoding.FiniteTreeDecomposition (occurrenceGraph clauses) T) :
    ∃ root : T, ∃ left separator right : Finset (V ⊕ C),
      GraphSeparator clauses left separator right ∧
      ValidSides (graphVarSide left separator) (graphClauseSide left separator) clauses ∧
      separator = D.bags root ∧
      3 * left.card ≤ 2 * Fintype.card (V ⊕ C) ∧
      3 * right.card ≤ 2 * Fintype.card (V ⊕ C) ∧
      separator.card ≤ D.width + 1 ∧
      Fintype.card (S (graphVarSide left separator)) +
        Fintype.card (CS (graphClauseSide left separator)) ≤ D.width + 1 ∧
      ∀ l : L (graphVarSide left separator) → Bool,
      ∀ r : R (graphVarSide left separator) → Bool,
      (splitCNFSat
        (leftMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
        (rightMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
        (separatorMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
        l r ↔
        ∃ a : V → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
          restrictLeft (graphVarSide left separator) a = l ∧
          restrictRight (graphVarSide left separator) a = r) := by
  obtain ⟨root, left, separator, right, hsep, hvalid, hBag, hL, hR, hB, hCost⟩ :=
    treeDecomposition_graphSeparator clauses D
  refine ⟨root, left, separator, right, hsep, hvalid, hBag, hL, hR, hB, hCost, ?_⟩
  intro l r
  exact graphSeparator_incidence_split_iff clauses left separator right hsep l r

#print axioms validSides_of_graphSeparator
#print axioms separatorVariableClauseCount_le_bag
#print axioms graphSeparator_incidence_split_iff
#print axioms treeDecomposition_graphSeparator
#print axioms treeDecomposition_incidence_split_iff

/-- Small boundary instance: clause 0 is a separator clause adjacent to a
left and a right variable; clause 1 is empty and lies on the left; variable 2
is isolated and lies on the right. -/
private def boundaryClauses (c : Fin 2) : List (Fin 3 × Bool) :=
  if c.val = 0 then [(0, true), (1, false)] else []

private def boundaryLeft : Finset (Fin 3 ⊕ Fin 2) :=
  {Sum.inl 0, Sum.inr 1}

private def boundarySeparator : Finset (Fin 3 ⊕ Fin 2) :=
  {Sum.inr 0}

private def boundaryRight : Finset (Fin 3 ⊕ Fin 2) :=
  {Sum.inl 1, Sum.inl 2}

private theorem boundaryGraphSeparator :
    GraphSeparator boundaryClauses boundaryLeft boundarySeparator boundaryRight := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro x
    fin_cases x <;> simp [boundaryLeft, boundarySeparator, boundaryRight]
  · intro x hx y hy
    fin_cases x <;> fin_cases y <;>
      simp [boundaryLeft, boundaryRight, occurrenceGraph, occurrenceAdj,
        Incidence, boundaryClauses] at *

example : GraphSeparator boundaryClauses boundaryLeft boundarySeparator boundaryRight :=
  boundaryGraphSeparator

example : boundaryClauses (1 : Fin 2) = [] := by decide

example : Incidence boundaryClauses (0 : Fin 2) (0 : Fin 3) := by
  exact ⟨true, by simp [boundaryClauses, Incidence]⟩

example : Incidence boundaryClauses (0 : Fin 2) (1 : Fin 3) := by
  exact ⟨false, by simp [boundaryClauses, Incidence]⟩

example : ¬ Incidence boundaryClauses (0 : Fin 2) (2 : Fin 3) := by
  simp [boundaryClauses, Incidence]

example :
      ValidSides (graphVarSide boundaryLeft boundarySeparator)
      (graphClauseSide boundaryLeft boundarySeparator) boundaryClauses :=
  validSides_of_graphSeparator boundaryClauses boundaryLeft boundarySeparator boundaryRight
    boundaryGraphSeparator


example (l : L (graphVarSide boundaryLeft boundarySeparator) → Bool)
    (r : R (graphVarSide boundaryLeft boundarySeparator) → Bool) :
    splitCNFSat
      (leftMap (graphVarSide boundaryLeft boundarySeparator)
        (graphClauseSide boundaryLeft boundarySeparator) boundaryClauses)
      (rightMap (graphVarSide boundaryLeft boundarySeparator)
        (graphClauseSide boundaryLeft boundarySeparator) boundaryClauses)
      (separatorMap (graphVarSide boundaryLeft boundarySeparator)
        (graphClauseSide boundaryLeft boundarySeparator) boundaryClauses)
      l r ↔
      ∃ a : Fin 3 → Bool, (∀ c, clauseSatisfied a (boundaryClauses c)) ∧
        restrictLeft (graphVarSide boundaryLeft boundarySeparator) a = l ∧
        restrictRight (graphVarSide boundaryLeft boundarySeparator) a = r :=
  graphSeparator_incidence_split_iff boundaryClauses boundaryLeft boundarySeparator
    boundaryRight boundaryGraphSeparator l r

/-- Contract for any finite tree decomposition of the signed-occurrence
incidence graph: the actual bag separator induces side maps, a balanced
partition of all incidence vertices, and an equivalent split-CNF semantics. -/
def TreeDecompositionIncidenceSplitStatement {V C T : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype T] [DecidableEq T]
    (clauses : C → List (V × Bool))
    (D : TreewidthEncoding.FiniteTreeDecomposition (occurrenceGraph clauses) T) : Prop :=
  ∃ root : T, ∃ left separator right : Finset (V ⊕ C),
    GraphSeparator clauses left separator right ∧
    ValidSides (graphVarSide left separator) (graphClauseSide left separator) clauses ∧
    separator = D.bags root ∧
    3 * left.card ≤ 2 * Fintype.card (V ⊕ C) ∧
    3 * right.card ≤ 2 * Fintype.card (V ⊕ C) ∧
    separator.card ≤ D.width + 1 ∧
    Fintype.card (S (graphVarSide left separator)) +
      Fintype.card (CS (graphClauseSide left separator)) ≤ D.width + 1 ∧
    ∀ l : L (graphVarSide left separator) → Bool,
    ∀ r : R (graphVarSide left separator) → Bool,
    (splitCNFSat
      (leftMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
      (rightMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
      (separatorMap (graphVarSide left separator) (graphClauseSide left separator) clauses)
      l r ↔
      ∃ a : V → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
        restrictLeft (graphVarSide left separator) a = l ∧
        restrictRight (graphVarSide left separator) a = r)

end TreewidthEncoding.ActualIncidenceSplit


