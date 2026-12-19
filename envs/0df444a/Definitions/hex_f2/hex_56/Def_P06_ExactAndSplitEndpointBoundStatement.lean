-- Prove2me | Definitions.hex_f2.hex_56.Def_P06_ExactAndSplitEndpointBoundStatement
-- name    : P06_ExactAndSplitEndpointBoundStatement
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:24:15.086+00:00
-- url     : https://prove2.me/theorems/f2565fe5-0cec-5a11-8160-11a235387c87
-- title:
--   Exact AND and split endpoint-bound statement
-- statement:
--   A self-contained statement and helper library for exact AND projections and finite CNF separator rectangle bounds, including proofs of the split rectangle cover, projected diagonal rectangle lower bound, and endpoint-count lemmas. The final exact split endpoint theorem is proved in solution.lean. No private staging imports are used.
-- source:
--   P06 local exact-AND/split-CNF endpoint bridge formalization.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

namespace TreewidthEncoding

/-- A separator key records values of separator variables and, independently,
    the side designated to satisfy each separator clause. -/
abbrev SepKey (S C : Type*) := (S → Bool) × (C → Bool)

/-- Cardinality of the separator key space: one bit for each separator
    variable and one bit for each separator clause. -/
@[instance_reducible]
noncomputable def sepKeyFintype (S C : Type*) [Fintype S] [Fintype C] :
    Fintype (SepKey S C) := by
  classical
  exact inferInstance

theorem sepKey_card (S C : Type*) [Fintype S] [Fintype C] :
    letI : Fintype (SepKey S C) := sepKeyFintype S C
    Fintype.card (SepKey S C) = 2 ^ (Fintype.card S + Fintype.card C) := by
  classical
  change Fintype.card ((S → Bool) × (C → Bool)) = _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
  simp [pow_add]

/-- Abstract satisfaction predicate for a CNF split by an incidence separator.
    `leftBase` and `rightBase` are clauses outside the separator; each separator
    clause has a separator-only, left-side, and right-side satisfaction test. -/
def splitSat {L R S CS : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (l : L → Bool) (r : R → Bool) : Prop :=
  ∃ s, leftBase l s ∧ rightBase r s ∧
    ∀ c, sOnly c s ∨ leftLit c s l ∨ rightLit c s r

def leftRectangle {L S CS : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (key : SepKey S CS) (l : L → Bool) : Prop :=
  leftBase l key.1 ∧
    ∀ c, key.2 c = false → sOnly c key.1 ∨ leftLit c key.1 l

def rightRectangle {R S CS : Type*}
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (key : SepKey S CS) (r : R → Bool) : Prop :=
  rightBase r key.1 ∧
    ∀ c, key.2 c = true → sOnly c key.1 ∨ rightLit c key.1 r

/-- Every satisfying assignment belongs to a rectangle indexed by its
    separator-variable values and a side choice for every separator clause.
    In particular, this is a cover by at most `2^(|S|+|CS|)` rectangles. -/
theorem splitSat_rectangle_cover {L R S CS : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (l : L → Bool) (r : R → Bool) :
    splitSat leftBase rightBase sOnly leftLit rightLit l r ↔
      ∃ key : SepKey S CS,
        leftRectangle leftBase sOnly leftLit key l ∧
        rightRectangle rightBase sOnly rightLit key r := by
  constructor
  · rintro ⟨s, hl, hr, hclauses⟩
    classical
    let choice : CS → Bool := fun c =>
      if sOnly c s then false else if leftLit c s l then false else true
    refine ⟨(s, choice), ?_, ?_⟩
    · constructor
      · exact hl
      · intro c hc
        change sOnly c s ∨ leftLit c s l
        by_cases hs : sOnly c s
        · exact Or.inl hs
        · have h := hclauses c
          rcases h with hs' | hlit | hrit
          · exact (hs hs').elim
          · exact Or.inr hlit
          · have hlit : leftLit c s l := by
              simpa [choice, hs] using hc
            exact Or.inr hlit
    · constructor
      · exact hr
      · intro c hc
        change sOnly c s ∨ rightLit c s r
        by_cases hs : sOnly c s
        · exact Or.inl hs
        · have h := hclauses c
          rcases h with hs' | hlit | hrit
          · exact (hs hs').elim
          · have hc' : choice c = true := hc
            simp [choice, hs, hlit] at hc'
          · exact Or.inr hrit
  · rintro ⟨⟨s, choice⟩, ⟨hl, hleft⟩, ⟨hr, hright⟩⟩
    refine ⟨s, hl, hr, ?_⟩
    intro c
    by_cases hs : sOnly c s
    · exact Or.inl hs
    · by_cases hc : choice c = false
      · have h := hleft c hc
        rcases h with hs' | hlit
        · exact (hs hs').elim
        · exact Or.inr (Or.inl hlit)
      · have ht : choice c = true := by
          cases h : choice c <;> simp_all
        have h := hright c ht
        rcases h with hs' | hrit
        · exact (hs hs').elim
        · exact Or.inr (Or.inr hrit)

/-- A clause is represented by the literals from the three parts of the
    variable partition. A literal `(v, b)` is true exactly when `v` has value
    `b`; negated literals use `b = false`. -/
structure LeftCNFClause (L S : Type*) where
  leftLits : List (L × Bool)
  sepLits : List (S × Bool)

structure RightCNFClause (R S : Type*) where
  rightLits : List (R × Bool)
  sepLits : List (S × Bool)

structure SeparatorCNFClause (L R S : Type*) where
  leftLits : List (L × Bool)
  rightLits : List (R × Bool)
  sepLits : List (S × Bool)

def clauseSatisfied {V : Type*} (a : V → Bool) (clause : List (V × Bool)) : Prop :=
  ∃ lit ∈ clause, a lit.1 = lit.2

def leftClausesSatisfied {L S CL : Type*}
    (clauses : CL → LeftCNFClause L S) (l : L → Bool) (s : S → Bool) : Prop :=
  ∀ c, clauseSatisfied l (clauses c).leftLits ∨
    clauseSatisfied s (clauses c).sepLits

def rightClausesSatisfied {R S CR : Type*}
    (clauses : CR → RightCNFClause R S) (r : R → Bool) (s : S → Bool) : Prop :=
  ∀ c, clauseSatisfied r (clauses c).rightLits ∨
    clauseSatisfied s (clauses c).sepLits

def separatorClausesSatOnS {L R S CS : Type*}
    (clauses : CS → SeparatorCNFClause L R S) : CS → (S → Bool) → Prop :=
  fun c s => clauseSatisfied s (clauses c).sepLits

def separatorClausesSatOnL {L R S CS : Type*}
    (clauses : CS → SeparatorCNFClause L R S) :
    CS → (S → Bool) → (L → Bool) → Prop :=
  fun c _s l => clauseSatisfied l (clauses c).leftLits

def separatorClausesSatOnR {L R S CS : Type*}
    (clauses : CS → SeparatorCNFClause L R S) :
    CS → (S → Bool) → (R → Bool) → Prop :=
  fun c _s r => clauseSatisfied r (clauses c).rightLits


def splitCNFSat {L R S CL CR CS : Type*}
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (l : L → Bool) (r : R → Bool) : Prop :=
  splitSat
    (leftClausesSatisfied leftClauses)
    (rightClausesSatisfied rightClauses)
    (@separatorClausesSatOnS L R S CS separatorClauses)
    (@separatorClausesSatOnL L R S CS separatorClauses)
    (@separatorClausesSatOnR L R S CS separatorClauses) l r

/-- Concrete finite CNF separator theorem. Clauses outside the separator use
    only their side's variables and separator variables; separator clauses may
    use both sides. The side bit for each separator clause yields the
    `2^(|S|+|CS|)` rectangle cover. -/
theorem splitCNF_rectangle_cover {L R S CL CR CS : Type*}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (l : L → Bool) (r : R → Bool) :
    splitCNFSat leftClauses rightClauses separatorClauses l r ↔
      ∃ key : SepKey S CS,
        leftRectangle
          (leftClausesSatisfied leftClauses)
          (@separatorClausesSatOnS L R S CS separatorClauses)
          (@separatorClausesSatOnL L R S CS separatorClauses) key l ∧
        rightRectangle
          (rightClausesSatisfied rightClauses)
          (@separatorClausesSatOnS L R S CS separatorClauses)
          (@separatorClausesSatOnR L R S CS separatorClauses) key r := by
  exact splitSat_rectangle_cover
    (leftClausesSatisfied leftClauses)
    (rightClausesSatisfied rightClauses)
    (@separatorClausesSatOnS L R S CS separatorClauses)
    (@separatorClausesSatOnL L R S CS separatorClauses)
    (@separatorClausesSatOnR L R S CS separatorClauses) l r

#print axioms splitCNF_rectangle_cover

/-- Existential projection of a separated CNF onto selected left output ports
    and right input ports, with a fixed left-side input assignment. -/
def portProjectionRelation {L R S CL CR CS : Type*} {k : ℕ}
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (fixedLeft : (L → Bool) → Prop)
    (leftOutput : (L → Bool) → (Fin k → Bool))
    (rightInput : (R → Bool) → (Fin k → Bool))
    (y x : Fin k → Bool) : Prop :=
  ∃ l r, splitCNFSat leftClauses rightClauses separatorClauses l r ∧
    fixedLeft l ∧ leftOutput l = y ∧ rightInput r = x

def leftProjectionRectangle {L R S CL CR CS : Type*} {k : ℕ}
    (leftClauses : CL → LeftCNFClause L S)
    (_rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (fixedLeft : (L → Bool) → Prop)
    (leftOutput : (L → Bool) → (Fin k → Bool))
    (key : SepKey S CS) (y : Fin k → Bool) : Prop :=
  ∃ l, fixedLeft l ∧ leftOutput l = y ∧
    leftRectangle
      (leftClausesSatisfied leftClauses)
      (@separatorClausesSatOnS L R S CS separatorClauses)
      (@separatorClausesSatOnL L R S CS separatorClauses) key l

def rightProjectionRectangle {L R S CL CR CS : Type*} {k : ℕ}
    (_leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (rightInput : (R → Bool) → (Fin k → Bool))
    (key : SepKey S CS) (x : Fin k → Bool) : Prop :=
  ∃ r, rightInput r = x ∧
    rightRectangle
      (rightClausesSatisfied rightClauses)
      (@separatorClausesSatOnS L R S CS separatorClauses)
      (@separatorClausesSatOnR L R S CS separatorClauses) key r

/-- The CNF separator cover remains a rectangle cover after fixing the left
    assignment and existentially projecting all other local variables. -/
theorem portProjection_rectangle_cover {L R S CL CR CS : Type*} {k : ℕ}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (fixedLeft : (L → Bool) → Prop)
    (leftOutput : (L → Bool) → (Fin k → Bool))
    (rightInput : (R → Bool) → (Fin k → Bool))
    (y x : Fin k → Bool) :
    portProjectionRelation leftClauses rightClauses separatorClauses
      fixedLeft leftOutput rightInput y x ↔
    ∃ key : SepKey S CS,
      leftProjectionRectangle leftClauses rightClauses separatorClauses
        fixedLeft leftOutput key y ∧
      rightProjectionRectangle leftClauses rightClauses separatorClauses
        rightInput key x := by
  constructor
  · rintro ⟨l, r, hsat, hfixed, hout, hin⟩
    obtain ⟨key, hL, hR⟩ :=
      (splitCNF_rectangle_cover leftClauses rightClauses separatorClauses l r).mp hsat
    exact ⟨key, ⟨l, hfixed, hout, hL⟩, ⟨r, hin, hR⟩⟩
  · rintro ⟨key, ⟨l, hfixed, hout, hL⟩, ⟨r, hin, hR⟩⟩
    have hsat :=
      (splitCNF_rectangle_cover leftClauses rightClauses separatorClauses l r).mpr
        ⟨key, hL, hR⟩
    exact ⟨l, r, hsat, hfixed, hout, hin⟩

/-- If fixing the left ports makes the selected outputs exactly equal to the
    selected right inputs, and every right-input string has a satisfying
    extension, the projected relation is precisely the equality relation. -/
theorem portProjection_is_diagonal {L R S CL CR CS : Type*} {k : ℕ}
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (fixedLeft : (L → Bool) → Prop)
    (leftOutput : (L → Bool) → (Fin k → Bool))
    (rightInput : (R → Bool) → (Fin k → Bool))
    (correct : ∀ l r, splitCNFSat leftClauses rightClauses separatorClauses l r →
      fixedLeft l → leftOutput l = rightInput r)
    (reachable : ∀ x, ∃ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r ∧
      fixedLeft l ∧ rightInput r = x) :
    ∀ y x, portProjectionRelation leftClauses rightClauses separatorClauses
      fixedLeft leftOutput rightInput y x ↔ y = x := by
  intro y x
  constructor
  · rintro ⟨l, r, hsat, hfixed, hout, hin⟩
    calc
      y = leftOutput l := hout.symm
      _ = rightInput r := correct l r hsat hfixed
      _ = x := hin
  · intro hxy
    subst y
    obtain ⟨l, r, hsat, hfixed, hin⟩ := reachable x
    refine ⟨l, r, hsat, hfixed, ?_, hin⟩
    rw [correct l r hsat hfixed, hin]

/-- A rectangle cover of the diagonal on any finite domain has at least as
    many rectangles as domain points. -/
theorem finite_diagonal_rectangle_lower_bound {X K : Type*}
    [Fintype X] [Fintype K]
    (A B : K → X → Prop)
    (coversDiagonal : ∀ x, ∃ i, A i x ∧ B i x)
    (rectanglesAreDiagonal : ∀ i x y, A i x → B i y → x = y) :
    Fintype.card X ≤ Fintype.card K := by
  classical
  let witness : X → K := fun x => Classical.choose (coversDiagonal x)
  have hw : Function.Injective witness := by
    intro x y hxy
    have hx := Classical.choose_spec (coversDiagonal x)
    have hy := Classical.choose_spec (coversDiagonal y)
    exact rectanglesAreDiagonal (witness x) x y hx.1 (hxy ▸ hy.2)
  exact Fintype.card_le_of_injective witness hw

/-- End-to-end one-direction endpoint bound. Once the left input ports are
    fixed (for AND outputs, all to `true`), an exact projected pairing relation
    forces the selected left outputs to equal the right endpoints. Its CNF
    separator cover therefore gives `2^k ≤ 2^s`, hence `k ≤ s`. -/
theorem projected_endpoint_count_le_separator_bits {L R S CL CR CS : Type*} {k s : ℕ}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (fixedLeft : (L → Bool) → Prop)
    (leftOutput : (L → Bool) → (Fin k → Bool))
    (rightInput : (R → Bool) → (Fin k → Bool))
    (correct : ∀ l r, splitCNFSat leftClauses rightClauses separatorClauses l r →
      fixedLeft l → leftOutput l = rightInput r)
    (reachable : ∀ x, ∃ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r ∧
      fixedLeft l ∧ rightInput r = x)
    (hBag : Fintype.card S + Fintype.card CS ≤ s) :
    k ≤ s := by
  classical
  letI : Fintype (SepKey S CS) := sepKeyFintype S CS
  let A : SepKey S CS → (Fin k → Bool) → Prop := fun key y =>
    leftProjectionRectangle leftClauses rightClauses separatorClauses
      fixedLeft leftOutput key y
  let B : SepKey S CS → (Fin k → Bool) → Prop := fun key x =>
    rightProjectionRectangle leftClauses rightClauses separatorClauses
      rightInput key x
  have hCover : ∀ x, ∃ key, A key x ∧ B key x := by
    intro x
    have hdiag := (portProjection_is_diagonal leftClauses rightClauses
      separatorClauses fixedLeft leftOutput rightInput correct reachable x x).mpr rfl
    obtain ⟨key, hA, hB⟩ :=
      (portProjection_rectangle_cover leftClauses rightClauses separatorClauses
        fixedLeft leftOutput rightInput x x).mp hdiag
    exact ⟨key, hA, hB⟩
  have hRect : ∀ key x y, A key x → B key y → x = y := by
    intro key x y hA hB
    have hrel := (portProjection_rectangle_cover leftClauses rightClauses
      separatorClauses fixedLeft leftOutput rightInput x y).mpr ⟨key, hA, hB⟩
    exact (portProjection_is_diagonal leftClauses rightClauses
      separatorClauses fixedLeft leftOutput rightInput correct reachable x y).mp hrel
  have hDomain :
      Fintype.card (Fin k → Bool) ≤ Fintype.card (SepKey S CS) :=
    finite_diagonal_rectangle_lower_bound A B hCover hRect
  have hBits : Fintype.card (Fin k → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hKey :
      Fintype.card (SepKey S CS) = 2 ^ (Fintype.card S + Fintype.card CS) := by
    simpa using sepKey_card S CS
  have hPow : 2 ^ k ≤ 2 ^ s := by
    rw [hBits, hKey] at hDomain
    exact hDomain.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hBag)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hPow

/-- A cover of the diagonal by `n` combinatorial rectangles needs at least
    `k` rectangles. The hypotheses say every diagonal point is covered and
    every rectangle is contained in the diagonal. -/
theorem diagonal_rectangles_lower_bound {k n : ℕ}
    (A B : Fin n → Fin k → Prop)
    (coversDiagonal : ∀ x, ∃ i, A i x ∧ B i x)
    (rectanglesAreDiagonal : ∀ i x y, A i x → B i y → x = y) : k ≤ n := by
  classical
  let witness : Fin k → Fin n := fun x => Classical.choose (coversDiagonal x)
  have hw : Function.Injective witness := by
    intro x y hxy
    have hx := Classical.choose_spec (coversDiagonal x)
    have hy := Classical.choose_spec (coversDiagonal y)
    exact rectanglesAreDiagonal (witness x) x y hx.1 (hxy ▸ hy.2)
  simpa using Fintype.card_le_of_injective witness hw

/-- Specialization to AND ports: each selected left output is the conjunction
    of its left and right input bits. Fixing selected left inputs to `true`
    turns every selected output into the corresponding right input. -/
theorem and_projected_endpoint_count_le_separator_bits
    {L R S CL CR CS : Type*} {k s : ℕ}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (leftInput : (L → Bool) → (Fin k → Bool))
    (leftOutput : (L → Bool) → (Fin k → Bool))
    (rightInput : (R → Bool) → (Fin k → Bool))
    (andCorrect : ∀ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r →
      leftOutput l = (fun i => leftInput l i && rightInput r i))
    (reachable : ∀ x, ∃ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r ∧
      leftInput l = (fun _ => true) ∧ rightInput r = x)
    (hBag : Fintype.card S + Fintype.card CS ≤ s) :
    k ≤ s := by
  apply projected_endpoint_count_le_separator_bits
    leftClauses rightClauses separatorClauses
    (fun l => leftInput l = (fun _ => true)) leftOutput rightInput
  · intro l r hsat hleft
    calc
      leftOutput l = (fun i => leftInput l i && rightInput r i) :=
        andCorrect l r hsat
      _ = rightInput r := by
        funext i
        simp [hleft]
  · exact reachable
  · exact hBag

/-- Port-level AND version: selected outputs and opposite endpoints are
    distinct variables on the appropriate sides, and fixing selected left
    inputs to one makes their output vector equal the right-endpoint vector. -/
theorem and_output_port_endpoint_bound
    {L R S CL CR CS : Type*} {k s : ℕ}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (leftClauses : CL → LeftCNFClause L S)
    (rightClauses : CR → RightCNFClause R S)
    (separatorClauses : CS → SeparatorCNFClause L R S)
    (leftInputPort leftOutputPort : Fin k → L)
    (rightEndpointPort : Fin k → R)
    (_hOutputsDistinct : Function.Injective leftOutputPort)
    (_hEndpointsDistinct : Function.Injective rightEndpointPort)
    (andCorrect : ∀ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r →
      ∀ i, l (leftOutputPort i) =
        (l (leftInputPort i) && r (rightEndpointPort i)))
    (reachable : ∀ (x : Fin k → Bool), ∃ l r,
      splitCNFSat leftClauses rightClauses separatorClauses l r ∧
      (∀ i, l (leftInputPort i) = true) ∧
      (∀ i, r (rightEndpointPort i) = x i))
    (hBag : Fintype.card S + Fintype.card CS ≤ s) :
    k ≤ s := by
  apply and_projected_endpoint_count_le_separator_bits
    leftClauses rightClauses separatorClauses
    (fun l i => l (leftInputPort i))
    (fun l i => l (leftOutputPort i))
    (fun r i => r (rightEndpointPort i))
  · intro l r hsat
    funext i
    rw [andCorrect l r hsat i]
  · intro x
    obtain ⟨l, r, hsat, hleft, hright⟩ := reachable x
    refine ⟨l, r, hsat, ?_, ?_⟩
    · funext i
      exact hleft i
    · funext i
      exact hright i
  · exact hBag

#print axioms and_output_port_endpoint_bound
#print axioms and_projected_endpoint_count_le_separator_bits

#print axioms sepKey_card
#print axioms splitSat_rectangle_cover
#print axioms finite_diagonal_rectangle_lower_bound
#print axioms projected_endpoint_count_le_separator_bits
#print axioms diagonal_rectangles_lower_bound

end TreewidthEncoding

namespace TreewidthEncoding.PairWidth

/-- An encoding is the exact Boolean AND relation after existentially
projecting auxiliary variables. -/
def ExactAndProjection {V E : Type*}
    (source target : E → V)
    (encoded : (V → Bool) → (E → Bool) → Prop) : Prop :=
  ∀ input output, encoded input output ↔
    ∀ e, output e = (input (source e) && input (target e))

end TreewidthEncoding.PairWidth

/-- Exact split endpoint bound statement. The relation-level soundness,
completeness, and port maps are explicit assumptions; this does not assert
that a tree decomposition provides them. -/
def P06_ExactAndSplitEndpointBoundStatement
    {V E L R S CL CR CS : Type*} {k s : Nat}
    [Fintype L] [Fintype R] [Fintype S] [Fintype CL] [Fintype CR] [Fintype CS]
    (source target : E → V) (witness : Fin k → E)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (hExact : TreewidthEncoding.PairWidth.ExactAndProjection source target encoded)
    (leftClauses : CL → TreewidthEncoding.LeftCNFClause L S)
    (rightClauses : CR → TreewidthEncoding.RightCNFClause R S)
    (separatorClauses : CS → TreewidthEncoding.SeparatorCNFClause L R S)
    (leftInputPort leftOutputPort : Fin k → L) (rightEndpointPort : Fin k → R)
    (inputFor : (Fin k → Bool) → V → Bool)
    (hLeft : ∀ x i, inputFor x (source (witness i)) = true)
    (hRight : ∀ x i, inputFor x (target (witness i)) = x i)
    (readInput : (L → Bool) → (R → Bool) → V → Bool)
    (readOutput : (L → Bool) → (R → Bool) → E → Bool)
    (hSound : ∀ l r, TreewidthEncoding.splitCNFSat
      leftClauses rightClauses separatorClauses l r →
      encoded (readInput l r) (readOutput l r))
    (hComplete : ∀ inp out, encoded inp out → ∃ l r,
      TreewidthEncoding.splitCNFSat leftClauses rightClauses separatorClauses l r ∧
      readInput l r = inp)
    (hLeftPort : ∀ l r i,
      readInput l r (source (witness i)) = l (leftInputPort i))
    (hRightPort : ∀ l r i,
      readInput l r (target (witness i)) = r (rightEndpointPort i))
    (hOutputPort : ∀ l r i,
      readOutput l r (witness i) = l (leftOutputPort i))
    (hBag : Fintype.card S + Fintype.card CS ≤ s) : Prop := k ≤ s


