-- Prove2me | Definitions.hex_6c.hex_04.Def_TwoSatSourceSignature
-- name    : TwoSatSourceSignature
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:13:08.248715+00:00
-- url     : https://prove2.me/theorems/6c0472ad-1bca-5be2-8616-3102829ba3be
-- title:
--   Finite two-CNF implication paths and source-slot signature contract
-- statement:
--   The definition file contains a self-contained genuine implication graph, including exact unit/binary clause shapes, SCC completeness, characteristic-two edge-defect telescoping, and the source-signature interface. The formula is a List so duplicate clauses remain distinct source slots; edge witnesses are resolved to Fin F.length positions. No private staging imports are used.
-- source:
--   Independent local formalization of finite 2-CNF SCC completeness and its actual source-slot two-boundary signature.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

noncomputable section

/-! A self-contained finite 2-CNF implication graph and its SCC
completeness direction. No pre-proved 2-SAT completeness theorem is imported. -/
namespace TwoSatImplicationPaths

open scoped Classical

abbrev Literal (n : Nat) := Fin n × Bool
/-- A list keeps duplicate clause occurrences instead of quotienting them away. -/
abbrev Formula (n : Nat) := List (Finset (Literal n))

def opposite {n : Nat} (l : Literal n) : Literal n := (l.1, !l.2)

def positive {n : Nat} (v : Fin n) : Literal n := (v, true)
def negative {n : Nat} (v : Fin n) : Literal n := (v, false)

theorem opposite_involutive {n : Nat} (l : Literal n) : opposite (opposite l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

/-- A genuine clause-induced implication: unit clauses give `¬t → t`;
binary clauses `{¬s,t}` give `s → t`. The clause equality is essential:
mere simultaneous occurrence of the two literals would create spurious
implications when one required literal is absent. -/
def ImpEdge {n : Nat} (F : Formula n) (s t : Literal n) : Prop :=
  ∃ c ∈ F, (c = {t} ∧ s = opposite t) ∨ c = {opposite s, t}

/-- Directed paths include zero-length paths. -/
inductive ImpPath {n : Nat} (F : Formula n) : Literal n → Literal n → Prop where
  | refl (s : Literal n) : ImpPath F s s
  | edge {s t : Literal n} : ImpEdge F s t → ImpPath F s t
  | trans {s t u : Literal n} : ImpPath F s t → ImpPath F t u → ImpPath F s u

theorem impEdge_dual {n : Nat} {F : Formula n} {s t : Literal n}
    (h : ImpEdge F s t) : ImpEdge F (opposite t) (opposite s) := by
  rcases h with ⟨c, hc, hcase | hcase⟩
  · refine ⟨c, hc, Or.inl ⟨?_, ?_⟩⟩
    · simpa [hcase.2, opposite_involutive] using hcase.1
    · simpa [opposite_involutive] using hcase.2.symm
  · refine ⟨c, hc, Or.inr ?_⟩
    rw [hcase]
    ext l
    simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc]

/-- Unit clauses contribute the edge `¬t → t`. -/
theorem unit_clause_edge {n : Nat} {F : Formula n}
    {t : Literal n} (hc : {t} ∈ F) :
    ImpEdge F (opposite t) t := by
  exact ⟨{t}, hc, Or.inl ⟨rfl, rfl⟩⟩

/-- A binary clause containing distinct literals `a,b` contributes the
complementary implication pair `¬a → b` and `¬b → a`. -/
theorem binary_clause_edges {n : Nat} {F : Formula n}
    {a b : Literal n} (hc : {a, b} ∈ F) :
    ImpEdge F (opposite a) b ∧ ImpEdge F (opposite b) a := by
  constructor
  · exact ⟨{a, b}, hc, Or.inr (by
      ext l
      simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc])⟩
  · exact ⟨{a, b}, hc, Or.inr (by
      ext l
      simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc])⟩


theorem impPath_dual {n : Nat} {F : Formula n} {s t : Literal n}
    (h : ImpPath F s t) : ImpPath F (opposite t) (opposite s) := by
  induction h with
  | refl s => simpa using ImpPath.refl (F := F) (opposite s)
  | edge h => exact ImpPath.edge (impEdge_dual h)
  | trans _ _ ih₁ ih₂ => exact ImpPath.trans ih₂ ih₁

def HasContradictorySCC {n : Nat} (F : Formula n) : Prop :=
  ∃ v : Fin n, ImpPath F (positive v) (negative v) ∧
    ImpPath F (negative v) (positive v)

def IsSatisfying {n : Nat} (F : Formula n) (a : Fin n → Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2
/-- Boundary regression: the opposite unit clauses force both implication
directions and have no satisfying Boolean assignment. -/
theorem opposite_unit_clauses_regression {n : Nat} (v : Fin n) :
    let F : Formula n :=
      [({positive v} : Finset (Literal n)), {negative v}]
    (¬ ∃ a : Fin n → Bool, IsSatisfying F a) ∧
      ImpPath F (positive v) (negative v) ∧
      ImpPath F (negative v) (positive v) := by
  dsimp
  constructor
  · intro ⟨a, hsat⟩
    have hpos : a v = true := by
      obtain ⟨l, hl, hval⟩ := hsat {positive v} (by simp)
      have : l = positive v := Finset.mem_singleton.mp hl
      subst l
      simpa [positive] using hval
    have hneg : a v = false := by
      obtain ⟨l, hl, hval⟩ := hsat {negative v} (by simp)
      have : l = negative v := Finset.mem_singleton.mp hl
      subst l
      simpa [negative] using hval
    rw [hpos] at hneg
    contradiction
  · constructor
    · exact ImpPath.edge
        (unit_clause_edge (F := [({positive v} : Finset (Literal n)), {negative v}])
          (t := negative v) (by simp))
    · exact ImpPath.edge
        (unit_clause_edge (F := [({positive v} : Finset (Literal n)), {negative v}])
          (t := positive v) (by simp))


/-- The finite set of literals reachable from one starting literal. -/
noncomputable def reachSet {n : Nat} (F : Formula n) (start : Literal n) :
    Finset (Literal n) :=
  Finset.univ.filter fun l => ImpPath F start l

theorem mem_reachSet {n : Nat} (F : Formula n) (start l : Literal n) :
    l ∈ reachSet F start ↔ ImpPath F start l := by
  simp [reachSet]

def SetConsistent {n : Nat} (S : Finset (Literal n)) : Prop :=
  ∀ l, l ∈ S → opposite l ∉ S

def PathClosed {n : Nat} (F : Formula n) (S : Finset (Literal n)) : Prop :=
  ∀ ⦃s t⦄, s ∈ S → ImpPath F s t → t ∈ S

def Complete {n : Nat} (S : Finset (Literal n)) : Prop :=
  ∀ v : Fin n, positive v ∈ S ∨ negative v ∈ S

def Good {n : Nat} (F : Formula n) (S : Finset (Literal n)) : Prop :=
  SetConsistent S ∧ PathClosed F S

theorem reachSet_pathClosed {n : Nat} {F : Formula n} (start : Literal n) :
    PathClosed F (reachSet F start) := by
  intro s t hs hpath
  exact (mem_reachSet F start t).2
    (ImpPath.trans ((mem_reachSet F start s).1 hs) hpath)

theorem noBad_literal_cycle {n : Nat} {F : Formula n}
    (hno : ¬ HasContradictorySCC F) (l : Literal n) :
    ¬ (ImpPath F l (opposite l) ∧ ImpPath F (opposite l) l) := by
  intro h
  rcases l with ⟨v, b⟩
  cases b
  · apply hno
    exact ⟨v, by simpa [positive, negative, opposite] using h.2,
      by simpa [positive, negative, opposite] using h.1⟩
  · apply hno
    exact ⟨v, by simpa [positive, negative, opposite] using h.1,
      by simpa [positive, negative, opposite] using h.2⟩

theorem reach_conflict_path {n : Nat} {F : Formula n}
    (l : Literal n) (hbad : ¬ SetConsistent (reachSet F l)) :
    ImpPath F l (opposite l) := by
  by_contra hnot
  apply hbad
  intro q hq hqop
  have hqpath := (mem_reachSet F l q).1 hq
  have hqoppPath := (mem_reachSet F l (opposite q)).1 hqop
  have hdual := impPath_dual hqpath
  exact hnot (ImpPath.trans hqoppPath hdual)

theorem reachSet_opposite_consistent {n : Nat} {F : Formula n}
    (hno : ¬ HasContradictorySCC F) (v : Fin n)
    (hposbad : ¬ SetConsistent (reachSet F (positive v))) :
    SetConsistent (reachSet F (negative v)) := by
  by_contra hnegbad
  have hposneg := reach_conflict_path (positive v) hposbad
  have hnegpos := reach_conflict_path (negative v) hnegbad
  apply hno
  exact ⟨v, by simpa [positive, negative, opposite] using hposneg,
    by simpa [positive, negative, opposite] using hnegpos⟩

theorem good_union_reachSet {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S)
    (start : Literal n) (hstartOpp : opposite start ∉ S)
    (hreachesGood : SetConsistent (reachSet F start)) :
    Good F (S ∪ reachSet F start) := by
  rcases hgood with ⟨hcons, hclosed⟩
  constructor
  · intro l hl hlopp
    rcases Finset.mem_union.mp hl with hlS | hlR
    · rcases Finset.mem_union.mp hlopp with hoS | hoR
      · exact hcons l hlS hoS
      · have hpath := (mem_reachSet F start (opposite l)).1 hoR
        have hdual := impPath_dual hpath
        have hdual' : ImpPath F l (opposite start) := by
          simpa only [opposite_involutive] using hdual
        have hstartIn : opposite start ∈ S := hclosed hlS hdual'
        exact hstartOpp hstartIn
    · rcases Finset.mem_union.mp hlopp with hoS | hoR
      · have hpath := (mem_reachSet F start l).1 hlR
        have hdual := impPath_dual hpath
        have hdual' : ImpPath F (opposite l) (opposite start) := by
          simpa only [opposite_involutive] using hdual
        have hstartIn : opposite start ∈ S := hclosed hoS hdual'
        exact hstartOpp hstartIn
      · exact hreachesGood l hlR hoR
  · intro s t hs hpath
    rcases Finset.mem_union.mp hs with hsS | hsR
    · exact Finset.mem_union_left _ (hclosed hsS hpath)
    · exact Finset.mem_union_right _ (reachSet_pathClosed start hsR hpath)
/-- If neither polarity is already chosen, extend by the reachable closure
of a consistent polarity. -/
noncomputable def extendAt {n : Nat} (F : Formula n)
    (S : Finset (Literal n)) (v : Fin n) : Finset (Literal n) :=
  if positive v ∈ S then S
  else if negative v ∈ S then S
  else if SetConsistent (reachSet F (positive v)) then
    S ∪ reachSet F (positive v)
  else S ∪ reachSet F (negative v)

theorem subset_extendAt {n : Nat} (F : Formula n)
    (S : Finset (Literal n)) (v : Fin n) :
    S ⊆ extendAt F S v := by
  classical
  intro l hl
  unfold extendAt
  split_ifs <;> simp_all

theorem assigned_extendAt {n : Nat} (F : Formula n)
    (S : Finset (Literal n)) (v : Fin n) :
    positive v ∈ extendAt F S v ∨ negative v ∈ extendAt F S v := by
  classical
  by_cases hp : positive v ∈ S
  · exact Or.inl (by simp [extendAt, hp])
  · by_cases hn : negative v ∈ S
    · exact Or.inr (by simp [extendAt, hp, hn])
    · by_cases hpos : SetConsistent (reachSet F (positive v))
      · have hmem : positive v ∈ reachSet F (positive v) :=
          (mem_reachSet F (positive v) (positive v)).2 (ImpPath.refl _)
        exact Or.inl (by simpa [extendAt, hp, hn, hpos] using
          (Finset.mem_union_right S hmem))
      · have hmem : negative v ∈ reachSet F (negative v) :=
          (mem_reachSet F (negative v) (negative v)).2 (ImpPath.refl _)
        exact Or.inr (by simpa [extendAt, hp, hn, hpos] using
          (Finset.mem_union_right S hmem))

theorem extendAt_good {n : Nat} {F : Formula n}
    (hno : ¬ HasContradictorySCC F) (S : Finset (Literal n))
    (v : Fin n) (hgood : Good F S) :
    Good F (extendAt F S v) := by
  classical
  by_cases hp : positive v ∈ S
  · simpa [extendAt, hp] using hgood
  · by_cases hn : negative v ∈ S
    · simpa [extendAt, hp, hn] using hgood
    · by_cases hpos : SetConsistent (reachSet F (positive v))
      · have hopp : opposite (positive v) ∉ S := by
          simpa [opposite, positive, negative] using hn
        have hu := good_union_reachSet hgood (positive v) hopp hpos
        simpa [extendAt, hp, hn, hpos] using hu
      · have hneg : SetConsistent (reachSet F (negative v)) :=
          reachSet_opposite_consistent hno v hpos
        have hnotNeg : negative v ∉ S := hn
        have hnotNegOpp : opposite (negative v) ∉ S := by
          simpa [opposite, positive, negative] using hp
        have hu := good_union_reachSet hgood (negative v)
          hnotNegOpp hneg
        simpa [extendAt, hp, hn, hpos] using hu

/-- Extend all variables, choosing either polarity while preserving a
consistent implication-closed literal set. -/
noncomputable def build {n : Nat} (F : Formula n) : List (Fin n) → Finset (Literal n)
  | [] => ∅
  | v :: rest => extendAt F (build F rest) v

theorem build_good {n : Nat} (F : Formula n)
    (hno : ¬ HasContradictorySCC F) (vs : List (Fin n)) :
    Good F (build F vs) := by
  induction vs with
  | nil =>
      simp [Good, SetConsistent, PathClosed, build]
  | cons v rest ih =>
      simpa [build] using extendAt_good hno (build F rest) v ih

theorem build_complete {n : Nat} (F : Formula n) :
    ∀ {vs : List (Fin n)} {v : Fin n}, v ∈ vs →
      positive v ∈ build F vs ∨ negative v ∈ build F vs := by
  intro vs
  induction vs with
  | nil =>
      intro v hv
      simp at hv
  | cons a rest ih =>
      intro v hv
      rcases List.mem_cons.mp hv with hEq | hmem
      · subst v
        simpa [build] using assigned_extendAt F (build F rest) a
      · rcases ih hmem with hp | hn
        · exact Or.inl (subset_extendAt F (build F rest) a hp)
        · exact Or.inr (subset_extendAt F (build F rest) a hn)


noncomputable def valuation {n : Nat} (S : Finset (Literal n)) (v : Fin n) : Bool :=
  if positive v ∈ S then true else false

theorem valuation_literal_iff {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S) (hcomplete : Complete S)
    (l : Literal n) :
    valuation S l.1 = l.2 ↔ l ∈ S := by
  rcases l with ⟨v, b⟩
  cases b
  · change (if (v, true) ∈ S then true else false) = false ↔
      (v, false) ∈ S
    constructor
    · intro hv
      by_cases hp : (v, true) ∈ S
      · simp [hp] at hv
      · rcases hcomplete v with hpos | hneg
        · exact False.elim (hp (by simpa [positive] using hpos))
        · exact by simpa [negative] using hneg
    · intro hn
      have hp : (v, true) ∉ S := by
        intro hpos
        have hnot := hgood.1 (positive v) (by simpa [positive] using hpos)
        have hopen : opposite (positive v) = negative v := by
          simp [opposite, positive, negative]
        rw [hopen] at hnot
        exact hnot (by simpa [negative] using hn)
      simp [hp]
  · change (if (v, true) ∈ S then true else false) = true ↔
      (v, true) ∈ S
    by_cases hp : (v, true) ∈ S <;> simp [hp]

theorem opposite_mem_of_literal_false {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S) (hcomplete : Complete S)
    (l : Literal n) (hfalse : valuation S l.1 ≠ l.2) :
    opposite l ∈ S := by
  rcases l with ⟨v, b⟩
  cases b
  · have hv : valuation S v = true := by
      cases hval : valuation S v <;> simp_all
    have hm : positive v ∈ S :=
      (valuation_literal_iff hgood hcomplete (positive v)).mp hv
    simpa [opposite, positive, negative] using hm
  · have hv : valuation S v = false := by
      cases hval : valuation S v <;> simp_all
    have hm : negative v ∈ S :=
      (valuation_literal_iff hgood hcomplete (negative v)).mp hv
    simpa [opposite, positive, negative] using hm

/-- Every nonempty clause of size at most two is true under a complete,
consistent, implication-closed literal set. -/
theorem satisfies_of_good_complete {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S) (hcomplete : Complete S)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty) :
    IsSatisfying F (valuation S) := by
  intro c hc
  have hcardpos : 0 < c.card := Finset.card_pos.mpr (hne c hc)
  have hcardCases : c.card = 1 ∨ c.card = 2 := by
    have hw := hwidth c hc
    omega
  rcases hcardCases with hcard | hcard
  · obtain ⟨a, hcEq⟩ := Finset.card_eq_one.mp hcard
    have ha : a ∈ c := by rw [hcEq]; simp
    by_cases hval : valuation S a.1 = a.2
    · exact ⟨a, ha, hval⟩
    · have hOpp : opposite a ∈ S :=
        opposite_mem_of_literal_false hgood hcomplete a hval
      have hedge : ImpEdge F (opposite a) a :=
        ⟨c, hc, Or.inl ⟨hcEq, rfl⟩⟩
      have hIn : a ∈ S := hgood.2 hOpp (ImpPath.edge hedge)
      exact False.elim ((hgood.1 a hIn) hOpp)
  · obtain ⟨a, b, hab, hcEq⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ c := by rw [hcEq]; simp
    have hb : b ∈ c := by rw [hcEq]; simp
    by_cases hsatA : valuation S a.1 = a.2
    · exact ⟨a, ha, hsatA⟩
    · by_cases hsatB : valuation S b.1 = b.2
      · exact ⟨b, hb, hsatB⟩
      · have hOppA : opposite a ∈ S :=
          opposite_mem_of_literal_false hgood hcomplete a hsatA
        have hOppB : opposite b ∈ S :=
          opposite_mem_of_literal_false hgood hcomplete b hsatB
        have hedge : ImpEdge F (opposite a) b :=
          ⟨c, hc, Or.inr (by
            rw [hcEq]
            ext l
            simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc])⟩
        have hbIn : b ∈ S := hgood.2 hOppA (ImpPath.edge hedge)
        exact False.elim ((hgood.1 b hbIn) hOppB)

/-- If no variable's two literals lie in one SCC, the finite 2-CNF has a
satisfying assignment. -/
theorem satisfying_of_no_contradictorySCC {n : Nat} (F : Formula n)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty)
    (hno : ¬ HasContradictorySCC F) :
    ∃ a : Fin n → Bool, IsSatisfying F a := by
  let S := build F (List.finRange n)
  have hgood : Good F S := by
    exact build_good F hno (List.finRange n)
  have hcomplete : Complete S := by
    intro v
    exact build_complete F (List.mem_finRange v)
  exact ⟨valuation S, satisfies_of_good_complete hgood hcomplete hwidth hne⟩

/-- Finite 2-CNF implication-graph completeness: unsatisfiability forces a
variable and paths in both directions between its two literals. -/
theorem unsat_implies_contradictorySCC {n : Nat} (F : Formula n)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty)
    (hunsat : ¬ ∃ a : Fin n → Bool, IsSatisfying F a) :
    HasContradictorySCC F := by
  by_contra hno
  obtain ⟨a, ha⟩ := satisfying_of_no_contradictorySCC F hwidth hne hno
  exact hunsat ⟨a, ha⟩

#print axioms unsat_implies_contradictorySCC
#print axioms unit_clause_edge
#print axioms binary_clause_edges

abbrev SourcePoly (n : Nat) := MvPolynomial (Fin n) (ZMod 2)

theorem sourcePoly_two_zero {n : Nat} : (2 : SourcePoly n) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  change MvPolynomial.C (2 : ZMod 2) = 0
  rw [h]
  simp

theorem sourcePoly_one_add_one {n : Nat} :
    (1 : SourcePoly n) + 1 = 0 := by
  calc
    (1 : SourcePoly n) + 1 = (2 : SourcePoly n) := by norm_num
    _ = 0 := sourcePoly_two_zero

def literalPolynomial {n : Nat} (l : Literal n) : SourcePoly n :=
  if l.2 then MvPolynomial.X l.1 else 1 + MvPolynomial.X l.1

def clauseSourcePolynomial {n : Nat} (c : Finset (Literal n)) : SourcePoly n :=
  ∏ l ∈ c, (1 + literalPolynomial l)

def edgeDefect {n : Nat} (p q : SourcePoly n) : SourcePoly n :=
  p * (1 + q)

def booleanSourcePolynomial {n : Nat} (v : Fin n) : SourcePoly n :=
  (MvPolynomial.X v)^2 + MvPolynomial.X v

theorem literalPolynomial_opposite {n : Nat} (l : Literal n) :
    literalPolynomial (opposite l) = 1 + literalPolynomial l := by
  rcases l with ⟨v, b⟩
  cases b
  · simp [literalPolynomial, opposite]
    calc
      MvPolynomial.X v = (1 : SourcePoly n) + 1 + MvPolynomial.X v := by
        rw [sourcePoly_one_add_one]
        simp
      _ = (1 : SourcePoly n) + (1 + MvPolynomial.X v) := by ring
  · simp [literalPolynomial, opposite]

theorem literalPolynomial_defect_is_boolean {n : Nat} (l : Literal n) :
    edgeDefect (literalPolynomial l) (literalPolynomial l) =
      booleanSourcePolynomial l.1 := by
  rcases l with ⟨v, b⟩
  cases b
  · have hcomp : (1 : SourcePoly n) +
      (1 + MvPolynomial.X v) = MvPolynomial.X v := by
      calc
        (1 : SourcePoly n) + (1 + MvPolynomial.X v) =
            ((1 : SourcePoly n) + 1) + MvPolynomial.X v := by ring
        _ = MvPolynomial.X v := by rw [sourcePoly_one_add_one]; simp
    simp [edgeDefect, literalPolynomial, booleanSourcePolynomial, hcomp]
    ring
  · simp [edgeDefect, literalPolynomial, booleanSourcePolynomial]
    ring

theorem edgeDefect_midpoint {n : Nat} (p q r : SourcePoly n) :
    edgeDefect p r =
      (1 + r) * edgeDefect p q + p * edgeDefect q r := by
  simp [edgeDefect]
  ring_nf
  have htwo : (2 : SourcePoly n) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    change MvPolynomial.C (2 : ZMod 2) = 0
    rw [h]
    simp
  rw [htwo]
  ring

theorem edgeDefect_complementary_sum {n : Nat} (p : SourcePoly n) :
    edgeDefect p (1 + p) + edgeDefect (1 + p) p = 1 := by
  simp [edgeDefect]
  ring_nf
  have htwo : (2 : SourcePoly n) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    change MvPolynomial.C (2 : ZMod 2) = 0
    rw [h]
    simp
  have hfour : (4 : SourcePoly n) = 0 := by
    have h : (4 : ZMod 2) = 0 := by decide
    change MvPolynomial.C (4 : ZMod 2) = 0
    rw [h]
    simp
  rw [htwo, hfour]
  ring

theorem clauseSource_singleton {n : Nat} (l : Literal n) :
    clauseSourcePolynomial ({l} : Finset (Literal n)) =
      1 + literalPolynomial l := by
  simp [clauseSourcePolynomial]

theorem clauseSource_pair {n : Nat} {a b : Literal n} (hab : a ≠ b) :
    clauseSourcePolynomial ({a, b} : Finset (Literal n)) =
      (1 + literalPolynomial a) * (1 + literalPolynomial b) := by
  simp [clauseSourcePolynomial, hab]

noncomputable def sourceSlotOfMem {α : Type} (xs : List α) {a : α}
    (ha : a ∈ xs) : Fin xs.length :=
  Classical.choose (show ∃ i : Fin xs.length, xs.get i = a by
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hget⟩
    exact ⟨⟨i, hi⟩, by simpa using hget⟩)

theorem sourceSlotOfMem_spec {α : Type} (xs : List α) {a : α}
    (ha : a ∈ xs) : xs.get (sourceSlotOfMem xs ha) = a :=
  Classical.choose_spec (show ∃ i : Fin xs.length, xs.get i = a by
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hget⟩
    exact ⟨⟨i, hi⟩, by simpa using hget⟩)

/-- Boundary regression: identical clauses at separate list positions remain
distinct source indices and are both indexed by `Fin F.length`. -/
theorem duplicate_clause_occurrences_keep_distinct_slots {n : Nat}
    (c : Finset (Literal n)) :
    ∃ i j : Fin ([c, c] : Formula n).length,
      i ≠ j ∧
      ([c, c] : Formula n).get i = c ∧
      ([c, c] : Formula n).get j = c := by
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_⟩
  · intro hij
    have hval : (⟨0, by decide⟩ : Fin 2).val = (⟨1, by decide⟩ : Fin 2).val :=
      congrArg Fin.val hij
    norm_num at hval
  · simp
  · simp

inductive SourceGenerator (n m : Nat)
  | clause : Fin m → SourceGenerator n m
  | boolean : Fin n → SourceGenerator n m
deriving DecidableEq

abbrev SourceTerm (n m : Nat) := SourceGenerator n m × SourcePoly n

def sourceGeneratorPolynomial {n : Nat} (F : Formula n)
    (g : SourceGenerator n F.length) : SourcePoly n :=
  match g with
  | .clause j => clauseSourcePolynomial (F.get j)
  | .boolean v => booleanSourcePolynomial v

def sourceTermsValue {n : Nat} (F : Formula n)
    (terms : List (SourceTerm n F.length)) : SourcePoly n :=
  (terms.map fun term => term.2 * sourceGeneratorPolynomial F term.1).sum

def scaleSourceTerms {n m : Nat} (a : SourcePoly n)
    (terms : List (SourceTerm n m)) : List (SourceTerm n m) :=
  terms.map fun term => (term.1, a * term.2)

structure EdgeSlotWitness {n : Nat} {F : Formula n} {s t : Literal n} where
  slot : Fin F.length
  coefficient : SourcePoly n
  realizes : coefficient * clauseSourcePolynomial (F.get slot) =
    edgeDefect (literalPolynomial s) (literalPolynomial t)

theorem edgeSlotWitness_exists {n : Nat} {F : Formula n} {s t : Literal n}
    (h : ImpEdge F s t) :
    Nonempty (EdgeSlotWitness (n := n) (F := F) (s := s) (t := t)) := by
  classical
  let c : Finset (Literal n) := Classical.choose h
  have hc : c ∈ F := (Classical.choose_spec h).1
  have hcase := (Classical.choose_spec h).2
  let j : Fin F.length := sourceSlotOfMem F hc
  have hj : F.get j = c := sourceSlotOfMem_spec F hc
  refine ⟨{
    slot := j
    coefficient := if t = opposite s then literalPolynomial s else 1
    realizes := ?_ }⟩
  by_cases hcomp : t = opposite s
  · have hsrc : s = opposite t := by
      calc
        s = opposite (opposite s) := (opposite_involutive s).symm
        _ = opposite t := by rw [hcomp]
    have hcSingle : c = {t} := by
      rcases hcase with hunit | hbinary
      · simpa [c] using hunit.1
      · have hbinary' : c = {opposite s, t} := by simpa [c] using hbinary
        rw [hbinary', hcomp]
        simp
    have hpoly : clauseSourcePolynomial (F.get j) =
        literalPolynomial s := by
      rw [hj, hcSingle, clauseSource_singleton, hsrc,
        literalPolynomial_opposite]
    have hcompPoly : 1 + literalPolynomial t = literalPolynomial s := by
      calc
        1 + literalPolynomial t = literalPolynomial (opposite t) :=
          (literalPolynomial_opposite t).symm
        _ = literalPolynomial s := by rw [hsrc]
    simp only [if_pos hcomp]
    rw [hpoly, edgeDefect, hcompPoly]
  · have hbin : c = {opposite s, t} := by
      rcases hcase with hunit | hbin
      · have hst : s = opposite t := by simpa [c] using hunit.2
        have hcontr : t = opposite s := by
          calc
            t = opposite (opposite t) := (opposite_involutive t).symm
            _ = opposite s := by rw [← hst]
        exact False.elim (hcomp hcontr)
      · simpa [c] using hbin
    have hdist : opposite s ≠ t := by
      intro hEq
      exact hcomp hEq.symm
    have hpoly : clauseSourcePolynomial (F.get j) =
        literalPolynomial s * (1 + literalPolynomial t) := by
      rw [hj, hbin, clauseSource_pair hdist,
        literalPolynomial_opposite]
      have hcompPoly : (1 : SourcePoly n) +
          ((1 : SourcePoly n) + literalPolynomial s) = literalPolynomial s := by
        calc
          (1 : SourcePoly n) + ((1 : SourcePoly n) + literalPolynomial s) =
              ((1 : SourcePoly n) + 1) + literalPolynomial s := by ring
          _ = literalPolynomial s := by rw [sourcePoly_one_add_one]; simp
      rw [hcompPoly]
    simp only [if_neg hcomp, one_mul]
    rw [hpoly, edgeDefect]


noncomputable def edgeSourceTerm {n : Nat} {F : Formula n}
    {s t : Literal n} (h : ImpEdge F s t) : SourceTerm n F.length :=
  let w := Classical.choice (edgeSlotWitness_exists h)
  (.clause w.slot, w.coefficient)

theorem edgeSourceTerm_value {n : Nat} {F : Formula n} {s t : Literal n}
    (h : ImpEdge F s t) :
    sourceTermsValue F [edgeSourceTerm h] =
      edgeDefect (literalPolynomial s) (literalPolynomial t) := by
  let w := Classical.choice (edgeSlotWitness_exists h)
  simpa [sourceTermsValue, edgeSourceTerm, sourceGeneratorPolynomial, w] using
    w.realizes

theorem scaleSourceTerms_value {n : Nat} (F : Formula n)
    (a : SourcePoly n) (terms : List (SourceTerm n F.length)) :
    sourceTermsValue F (scaleSourceTerms a terms) =
      a * sourceTermsValue F terms := by
  induction terms with
  | nil => simp [sourceTermsValue, scaleSourceTerms]
  | cons x xs ih =>
      change (a * x.2) * sourceGeneratorPolynomial F x.1 +
          sourceTermsValue F (scaleSourceTerms a xs) =
        a * (x.2 * sourceGeneratorPolynomial F x.1 +
          sourceTermsValue F xs)
      rw [ih]
      ring

theorem appendSourceTerms_value {n : Nat} (F : Formula n)
    (xs ys : List (SourceTerm n F.length)) :
    sourceTermsValue F (xs ++ ys) =
      sourceTermsValue F xs + sourceTermsValue F ys := by
  simp [sourceTermsValue]

theorem pathSourceTerms_exists {n : Nat} {F : Formula n} :
    ∀ {s t : Literal n}, (p : ImpPath F s t) →
      ∃ terms : List (SourceTerm n F.length),
        sourceTermsValue F terms =
          edgeDefect (literalPolynomial s) (literalPolynomial t) := by
  intro s t p
  induction p with
  | refl s =>
      refine ⟨[(.boolean s.1, 1)], ?_⟩
      simpa [sourceTermsValue, sourceGeneratorPolynomial, edgeDefect] using
        (literalPolynomial_defect_is_boolean s).symm
  | edge h =>
      exact ⟨[edgeSourceTerm h], edgeSourceTerm_value h⟩
  | @trans s mid t p q ihp ihq =>
      obtain ⟨tp, htp⟩ := ihp
      obtain ⟨tq, htq⟩ := ihq
      refine ⟨scaleSourceTerms (1 + literalPolynomial t) tp ++
        scaleSourceTerms (literalPolynomial s) tq, ?_⟩
      rw [appendSourceTerms_value, scaleSourceTerms_value,
        scaleSourceTerms_value, htp, htq]
      exact (edgeDefect_midpoint _ _ _).symm

noncomputable def pathSourceTerms {n : Nat} {F : Formula n}
    {s t : Literal n} (p : ImpPath F s t) : List (SourceTerm n F.length) :=
  Classical.choose (pathSourceTerms_exists p)

theorem pathSourceTerms_value {n : Nat} {F : Formula n} {s t : Literal n}
    (p : ImpPath F s t) :
    sourceTermsValue F (pathSourceTerms p) =
      edgeDefect (literalPolynomial s) (literalPolynomial t) :=
  Classical.choose_spec (pathSourceTerms_exists p)


/-- Opposite implication paths induce an exact two-boundary source-slot
signature identity in the characteristic-two polynomial ring. -/
theorem twoBoundary_sourceSignature {n : Nat} {F : Formula n}
    (v : Fin n)
    (p : ImpPath F (positive v) (negative v))
    (q : ImpPath F (negative v) (positive v)) :
    sourceTermsValue F (pathSourceTerms p ++ pathSourceTerms q) = 1 := by
  rw [appendSourceTerms_value, pathSourceTerms_value p,
    pathSourceTerms_value q]
  have hcomp : literalPolynomial (negative v) =
      1 + literalPolynomial (positive v) := by
    simpa [negative, positive, opposite] using
      (literalPolynomial_opposite (positive v))
  rw [hcomp]
  exact edgeDefect_complementary_sum (literalPolynomial (positive v))


/-- Regression: a genuine binary clause `{a,b}` cannot create the spurious
unit-like edge `¬a → a` unless `b=a`. -/
theorem binary_clause_no_spurious_unit_edge {n : Nat}
    {a b : Literal n} (hab : a ≠ b) :
    ¬ ImpEdge [{a, b}] (opposite a) a := by
  intro h
  rcases h with ⟨c, hmem, hcase⟩
  have hc : c = {a, b} := by simpa using hmem
  rcases hcase with ⟨hunit, hsrc⟩ | hbinary
  · have heq : ({a, b} : Finset (Literal n)) = {a} :=
      hc.symm.trans hunit
    have hb : b ∈ ({a} : Finset (Literal n)) := by
      rw [← heq]
      simp
    exact hab (Finset.mem_singleton.mp hb).symm
  · have heq : ({a, b} : Finset (Literal n)) = {a, a} := by
      calc
        {a, b} = c := hc.symm
        _ = {opposite (opposite a), a} := hbinary
        _ = {a, a} := by simp [opposite_involutive]
    have hb : b ∈ ({a, a} : Finset (Literal n)) := by
      rw [← heq]
      simp
    exact hab (Finset.mem_singleton.mp (by simpa using hb)).symm


#check impPath_dual
#check HasContradictorySCC
#print axioms extendAt_good
#print axioms assigned_extendAt

#print axioms build_good
#print axioms build_complete
#print axioms valuation_literal_iff
#print axioms opposite_mem_of_literal_false

#print axioms impPath_dual

end TwoSatImplicationPaths

/-- Definition-only contract for unsatisfiable finite nonempty width-two
CNFs and their actual clause-slot two-path source signature. -/
def TwoSatSourceSignature : Prop :=
  ∀ {n : Nat} (F : TwoSatImplicationPaths.Formula n),
    (∀ c ∈ F, c.card ≤ 2) →
    (∀ c ∈ F, c.Nonempty) →
    (¬ ∃ a : Fin n → Bool, TwoSatImplicationPaths.IsSatisfying F a) →
    ∃ v : Fin n,
      ∃ p : TwoSatImplicationPaths.ImpPath F
        (TwoSatImplicationPaths.positive v) (TwoSatImplicationPaths.negative v),
      ∃ q : TwoSatImplicationPaths.ImpPath F
        (TwoSatImplicationPaths.negative v) (TwoSatImplicationPaths.positive v),
        TwoSatImplicationPaths.sourceTermsValue F
          (TwoSatImplicationPaths.pathSourceTerms p ++
            TwoSatImplicationPaths.pathSourceTerms q) = 1

end


