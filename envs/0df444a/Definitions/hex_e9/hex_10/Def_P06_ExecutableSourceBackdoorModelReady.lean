-- Prove2me | Definitions.hex_e9.hex_10.Def_P06_ExecutableSourceBackdoorModelReady
-- name    : P06_ExecutableSourceBackdoorModelReady
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:40:15.924191+00:00
-- url     : https://prove2.me/theorems/e910ff9d-b5b6-589c-aad7-261d218b64b0
-- title:
--   Executable source-preserving strong-backdoor model
-- statement:
--   A standalone finite source-indexed CNF model and concrete list-based conflict-edge enumerator with four-way bounded search. The matching Definitions module is byte-identical to definition.lean and imports Mathlib only.
-- source:
--   P06 source-preserving strong-backdoor candidate; local independently checked executable refinement. No originality claim.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset


namespace SourcePreserving

abbrev Literal (α : Type) := α × Bool

def uniformSigns {α : Type} (L : Finset (Literal α)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2

/-- A family of literals with no variable occurring in both polarities can
be falsified simultaneously. This is the consistency step in the reverse
方向 of the source-preserving triple characterization. -/
theorem exists_assignment_falsifying_uniform_literals
    {α : Type} [DecidableEq α] (L : Finset (Literal α))
    (h : uniformSigns L) :
    ∃ ρ : α → Bool, ∀ l ∈ L, ρ l.1 ≠ l.2 := by
  let ρ : α → Bool := fun x => if (x, true) ∈ L then false else true
  refine ⟨ρ, ?_⟩
  rintro ⟨v, s⟩ hl
  by_cases hp : (v, true) ∈ L
  · have hsame := h (v, true) hp (v, s) hl rfl
    cases s with
    | false => simp at hsame
    | true => simp [ρ, hp]
  · cases s with
    | false => simp [ρ, hp]
    | true =>
        have : (v, true) ∈ L := by simpa using hl
        exact (hp this).elim

theorem uniformSigns_iff_falsifiable
    {α : Type} [DecidableEq α] (L : Finset (Literal α)) :
    uniformSigns L ↔ ∃ ρ : α → Bool, ∀ l ∈ L, ρ l.1 ≠ l.2 := by
  constructor
  · exact exists_assignment_falsifying_uniform_literals L
  · rintro ⟨ρ, hρ⟩ a ha b hb hab
    rcases a with ⟨x, s⟩
    rcases b with ⟨y, t⟩
    simp only [Prod.mk.injEq] at hab
    subst y
    cases s <;> cases t
    · rfl
    · have h1 := hρ (x, false) ha
      have h2 := hρ (x, true) hb
      simp_all
    · have h1 := hρ (x, true) ha
      have h2 := hρ (x, false) hb
      simp_all
    · rfl


def restrictedLiterals {α : Type} [DecidableEq α]
    (B : Finset α) (L : Finset (Literal α)) : Finset (Literal α) :=
  L.filter fun l => l.1 ∈ B

def conflictWitness {α : Type} [DecidableEq α]
    (B : Finset α) (L : Finset (Literal α)) : Prop :=
  ∃ x ∈ B, (x, false) ∈ L ∧ (x, true) ∈ L

def survives {α : Type} [DecidableEq α]
    (B : Finset α) (ρ : α → Bool) (C : Finset (Literal α)) : Prop :=
  ∀ l ∈ C, l.1 ∈ B → ρ l.1 ≠ l.2

theorem uniformSigns_iff_noConflict {α : Type} [DecidableEq α]
    (B : Finset α) (L : Finset (Literal α)) :
    uniformSigns (restrictedLiterals B L) ↔ ¬ conflictWitness B L := by
  constructor
  · intro hu ⟨x, hxB, hfalse, htrue⟩
    have hf : (x, false) ∈ restrictedLiterals B L := by
      simp [restrictedLiterals, hxB, hfalse]
    have ht : (x, true) ∈ restrictedLiterals B L := by
      simp [restrictedLiterals, hxB, htrue]
    have heq := hu (x, false) hf (x, true) ht rfl
    cases heq
  · intro hn a ha b hb hab
    rcases a with ⟨x, s⟩
    rcases b with ⟨y, t⟩
    simp only [Prod.mk.injEq] at hab
    subst y
    simp only [restrictedLiterals, Finset.mem_filter] at ha hb
    rcases ha with ⟨haL, haB⟩
    rcases hb with ⟨hbL, hbB⟩
    cases s <;> cases t
    · rfl
    · exfalso
      exact hn ⟨x, haB, haL, hbL⟩
    · exfalso
      exact hn ⟨x, haB, hbL, haL⟩
    · rfl

theorem exists_assignment_falsifying_restrictedLiterals_iff_noConflict
    {α : Type} [DecidableEq α] (B : Finset α) (L : Finset (Literal α)) :
    (∃ ρ : α → Bool, ∀ l ∈ restrictedLiterals B L, ρ l.1 ≠ l.2) ↔
      ¬ conflictWitness B L := by
  rw [← uniformSigns_iff_falsifiable (restrictedLiterals B L)]
  exact uniformSigns_iff_noConflict B L

theorem exists_assignment_three_survive_iff_noConflict
    {α : Type} [DecidableEq α] (B : Finset α)
    (C₁ C₂ C₃ : Finset (Literal α)) :
    (∃ ρ : α → Bool,
      survives B ρ C₁ ∧ survives B ρ C₂ ∧ survives B ρ C₃) ↔
      ¬ conflictWitness B (C₁ ∪ C₂ ∪ C₃) := by
  have hsurv :
      (∃ ρ : α → Bool,
        survives B ρ C₁ ∧ survives B ρ C₂ ∧ survives B ρ C₃) ↔
      ∃ ρ : α → Bool,
        ∀ l ∈ restrictedLiterals B (C₁ ∪ C₂ ∪ C₃), ρ l.1 ≠ l.2 := by
    constructor
    · rintro ⟨ρ, h₁, h₂, h₃⟩
      refine ⟨ρ, ?_⟩
      intro l hl
      simp only [restrictedLiterals, Finset.mem_filter] at hl
      rcases hl with ⟨hl, hB⟩
      rcases Finset.mem_union.mp hl with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h₁ l h1 hB
        · exact h₂ l h2 hB
      · exact h₃ l h3 hB
    · rintro ⟨ρ, hρ⟩
      refine ⟨ρ, ?_, ?_, ?_⟩
      · intro l hl hB
        apply hρ l
        apply Finset.mem_filter.mpr
        have h12 : l ∈ C₁ ∪ C₂ := Finset.mem_union.mpr (Or.inl hl)
        have hu : l ∈ (C₁ ∪ C₂) ∪ C₃ := Finset.mem_union.mpr (Or.inl h12)
        exact ⟨hu, hB⟩
      · intro l hl hB
        apply hρ l
        apply Finset.mem_filter.mpr
        have h12 : l ∈ C₁ ∪ C₂ := Finset.mem_union.mpr (Or.inr hl)
        have hu : l ∈ (C₁ ∪ C₂) ∪ C₃ := Finset.mem_union.mpr (Or.inl h12)
        exact ⟨hu, hB⟩
      · intro l hl hB
        apply hρ l
        apply Finset.mem_filter.mpr
        have hu : l ∈ (C₁ ∪ C₂) ∪ C₃ := Finset.mem_union.mpr (Or.inr hl)
        exact ⟨hu, hB⟩
  rw [hsurv]
  exact exists_assignment_falsifying_restrictedLiterals_iff_noConflict B
    (C₁ ∪ C₂ ∪ C₃)

def tripleEdgeHit {α : Type} [DecidableEq α]
    (B : Finset α) (x : α) (C₁ C₂ C₃ : Finset (Literal α)) : Prop :=
  x ∈ B ∨ conflictWitness B (C₁ ∪ C₂ ∪ C₃)

def nonXliterals {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset (Literal α) :=
  L.filter fun l => l.1 ≠ x

def positiveLiterals {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset (Literal α) :=
  (nonXliterals x L).filter fun l => l.2 = true

def negativeLiterals {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset (Literal α) :=
  (nonXliterals x L).filter fun l => l.2 ≠ true

def conflictVariables {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset α :=
  (L.image Prod.fst).filter fun y =>
    y ≠ x ∧ (y, false) ∈ L ∧ (y, true) ∈ L

theorem conflictVariables_card_le_three
    {α : Type} [DecidableEq α] (x : α) (L : Finset (Literal α))
    (hL : (nonXliterals x L).card ≤ 6) :
    (conflictVariables x L).card ≤ 3 := by
  have hposSubset :
      conflictVariables x L ⊆ (positiveLiterals x L).image Prod.fst := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyimg, ⟨hyx, hfalse, htrue⟩⟩
    rcases Finset.mem_image.mp hyimg with ⟨l, hl, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(l.1, true), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨htrue, hyx⟩
    · rfl
  have hpos := (Finset.card_le_card hposSubset).trans Finset.card_image_le
  have hnegSubset :
      conflictVariables x L ⊆ (negativeLiterals x L).image Prod.fst := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyimg, ⟨hyx, hfalse, htrue⟩⟩
    rcases Finset.mem_image.mp hyimg with ⟨l, hl, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(l.1, false), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨hfalse, hyx⟩
    · simp
  have hneg := (Finset.card_le_card hnegSubset).trans Finset.card_image_le
  have hpartition :
      (positiveLiterals x L).card + (negativeLiterals x L).card =
        (nonXliterals x L).card := by
    simp only [positiveLiterals, negativeLiterals]
    exact Finset.card_filter_add_card_filter_not
      (s := nonXliterals x L) (p := fun l => l.2 = true)
  omega

def containsVariable {α : Type} [DecidableEq α]
    (x : α) (C : Finset (Literal α)) : Prop :=
  ∃ s : Bool, (x, s) ∈ C

def sourceEdge {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset α :=
  insert x (conflictVariables x L)
def sourceEdgeHit {α : Type} [DecidableEq α]
    (B : Finset α) (x : α) (L : Finset (Literal α)) : Prop :=
  ∃ y ∈ sourceEdge x L, y ∈ B

theorem tripleEdgeHit_iff_sourceEdgeHit
    {α : Type} [DecidableEq α] (B : Finset α) (x : α)
    (L : Finset (Literal α)) :
    (x ∈ B ∨ conflictWitness B L) ↔ sourceEdgeHit B x L := by
  constructor
  · rintro (hx | ⟨y, hyB, hfalse, htrue⟩)
    · exact ⟨x, Finset.mem_insert_self x _, hx⟩
    · by_cases hyx : y = x
      · subst y
        exact ⟨x, Finset.mem_insert_self x _, hyB⟩
      · have hyconf : y ∈ conflictVariables x L := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_image.mpr ⟨(y, false), hfalse, rfl⟩, hyx, hfalse, htrue⟩
        exact ⟨y, Finset.mem_insert_of_mem hyconf, hyB⟩
  · rintro ⟨y, hyEdge, hyB⟩
    rcases Finset.mem_insert.mp hyEdge with hyx | hyconf
    · exact Or.inl (by simpa [hyx] using hyB)
    · rcases Finset.mem_filter.mp hyconf with ⟨_, ⟨_, hfalse, htrue⟩⟩
      exact Or.inr ⟨y, hyB, hfalse, htrue⟩


theorem sourceEdge_card_le_four_of_six_nonx_literals
    {α : Type} [DecidableEq α] (x : α) (L : Finset (Literal α))
    (hL : (nonXliterals x L).card ≤ 6) :
    (sourceEdge x L).card ≤ 4 := by
  have hc := conflictVariables_card_le_three x L hL
  unfold sourceEdge
  exact (Finset.card_insert_le x _).trans (by omega)

theorem nonXliterals_card_le_two_of_clause_width
    {α : Type} [DecidableEq α] (x : α) (C : Finset (Literal α))
    (hwidth : C.card ≤ 3) (hocc : containsVariable x C) :
    (nonXliterals x C).card ≤ 2 := by
  rcases hocc with ⟨s, hs⟩
  have hn : (C.filter fun l => l.1 = x).Nonempty := by
    refine ⟨(x, s), ?_⟩
    simp [hs]
  have hpos : 1 ≤ (C.filter fun l => l.1 = x).card :=
    Finset.one_le_card.mpr hn
  have hpart :
      (C.filter fun l => l.1 = x).card +
        (nonXliterals x C).card = C.card := by
    simpa [nonXliterals, ne_eq] using
      (Finset.card_filter_add_card_filter_not
        (s := C) (p := fun l => l.1 = x))
  omega

theorem triple_nonXliterals_card_le_six_of_width_three
    {α : Type} [DecidableEq α] (x : α)
    (C₁ C₂ C₃ : Finset (Literal α))
    (hw₁ : C₁.card ≤ 3) (hw₂ : C₂.card ≤ 3) (hw₃ : C₃.card ≤ 3)
    (ho₁ : containsVariable x C₁) (ho₂ : containsVariable x C₂)
    (ho₃ : containsVariable x C₃) :
    (nonXliterals x (C₁ ∪ C₂ ∪ C₃)).card ≤ 6 := by
  have h₁ := nonXliterals_card_le_two_of_clause_width x C₁ hw₁ ho₁
  have h₂ := nonXliterals_card_le_two_of_clause_width x C₂ hw₂ ho₂
  have h₃ := nonXliterals_card_le_two_of_clause_width x C₃ hw₃ ho₃
  have heq :
      nonXliterals x (C₁ ∪ C₂ ∪ C₃) =
        (nonXliterals x C₁ ∪ nonXliterals x C₂) ∪
          nonXliterals x C₃ := by
    simp [nonXliterals, Finset.filter_union]
  rw [heq]
  calc
    _ ≤ (nonXliterals x C₁ ∪ nonXliterals x C₂).card +
        (nonXliterals x C₃).card := Finset.card_union_le _ _
    _ ≤ (nonXliterals x C₁).card + (nonXliterals x C₂).card +
        (nonXliterals x C₃).card := by
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 6 := by omega

theorem sourceEdge_card_le_four_of_width_three
    {α : Type} [DecidableEq α] (x : α)
    (C₁ C₂ C₃ : Finset (Literal α))
    (hw₁ : C₁.card ≤ 3) (hw₂ : C₂.card ≤ 3) (hw₃ : C₃.card ≤ 3)
    (ho₁ : containsVariable x C₁) (ho₂ : containsVariable x C₂)
    (ho₃ : containsVariable x C₃) :
    (sourceEdge x (C₁ ∪ C₂ ∪ C₃)).card ≤ 4 := by
  apply sourceEdge_card_le_four_of_six_nonx_literals
  exact triple_nonXliterals_card_le_six_of_width_three
    x C₁ C₂ C₃ hw₁ hw₂ hw₃ ho₁ ho₂ ho₃
abbrev SourceTriple (α : Type) (n : Nat) :=
  α × (Fin n × (Fin n × Fin n))

def sourceTripleValid {α : Type} [DecidableEq α] {n : Nat}
    (C : Fin n → Finset (Literal α)) (t : SourceTriple α n) : Prop :=
  t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.2 ∧
    containsVariable t.1 (C t.2.1) ∧
    containsVariable t.1 (C t.2.2.1) ∧
    containsVariable t.1 (C t.2.2.2)

noncomputable def sourceEdgeFamily {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) : Finset (Finset α) := by
  classical
  exact (Finset.univ.filter (sourceTripleValid C)).image fun t =>
    sourceEdge t.1 (C t.2.1 ∪ C t.2.2.1 ∪ C t.2.2.2)

theorem sourceEdgeFamily_card_le {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) :
    (sourceEdgeFamily C).card ≤ Fintype.card (SourceTriple α n) := by
  classical
  unfold sourceEdgeFamily
  exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)
theorem sourceTripleCount {α : Type} [Fintype α] (n : Nat) :
    Fintype.card (SourceTriple α n) = Fintype.card α * n * n * n := by
  simp [SourceTriple, Nat.mul_assoc]

theorem sourceEdgeFamily_card_le_poly {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) :
    (sourceEdgeFamily C).card ≤ Fintype.card α * n * n * n :=
  (sourceEdgeFamily_card_le C).trans (by rw [sourceTripleCount])


theorem sourceEdgeFamily_rank_four {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α))
    (hwidth : ∀ i, (C i).card ≤ 3) :
    ∀ E ∈ sourceEdgeFamily C, E.card ≤ 4 := by
  classical
  intro E hE
  unfold sourceEdgeFamily at hE
  rcases Finset.mem_image.mp hE with ⟨t, ht, rfl⟩
  rcases Finset.mem_filter.mp ht with ⟨_, hvalid⟩
  rcases hvalid with ⟨hij, hjk, hik, hxi, hxj, hxk⟩
  exact sourceEdge_card_le_four_of_width_three t.1 (C t.2.1) (C t.2.2.1) (C t.2.2.2)
    (hwidth t.2.1) (hwidth t.2.2.1) (hwidth t.2.2.2) hxi hxj hxk


def noTripleResidual {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) : Prop :=
  ∀ x i j k, i ≠ j → j ≠ k → i ≠ k →
    x ∉ B → containsVariable x (C i) →
    containsVariable x (C j) → containsVariable x (C k) →
    ¬ ∃ ρ : α → Bool,
      survives B ρ (C i) ∧ survives B ρ (C j) ∧ survives B ρ (C k)

noncomputable def residualOccurrenceIndices {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (ρ : α → Bool) (x : α)
    (C : Fin n → Finset (Literal α)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    x ∉ B ∧ containsVariable x (C i) ∧ survives B ρ (C i)

def strongDoubleOccurrence {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) : Prop :=
  ∀ ρ x, (residualOccurrenceIndices B ρ x C).card ≤ 2


def hitsEverySourceEdge {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) : Prop :=
  ∀ x i j k, i ≠ j → j ≠ k → i ≠ k →
    containsVariable x (C i) → containsVariable x (C j) →
    containsVariable x (C k) →
    sourceEdgeHit B x (C i ∪ C j ∪ C k)


theorem triple_source_blocked_iff_edgeHit
    {α : Type} [DecidableEq α] (B : Finset α) (x : α)
    (C₁ C₂ C₃ : Finset (Literal α)) :
    (x ∈ B ∨
      ¬ ∃ ρ : α → Bool,
        survives B ρ C₁ ∧ survives B ρ C₂ ∧ survives B ρ C₃)
      ↔ tripleEdgeHit B x C₁ C₂ C₃ := by
  classical
  by_cases hx : x ∈ B
  · simp [tripleEdgeHit, hx]
  · simp only [tripleEdgeHit, hx, false_or]
    have h := exists_assignment_three_survive_iff_noConflict B C₁ C₂ C₃
    refine ⟨?_, ?_⟩
    · intro hne
      by_contra hnc
      exact hne (h.mpr hnc)
    · intro hc he
      exact (h.mp he) hc

theorem noTripleResidual_iff_hittingSourceEdges
    {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) :
    noTripleResidual B C ↔ hitsEverySourceEdge B C := by
  constructor
  · intro hstrong x i j k hij hjk hik hxi hxj hxk
    by_cases hx : x ∈ B
    · exact (tripleEdgeHit_iff_sourceEdgeHit B x (C i ∪ C j ∪ C k)).mp (Or.inl hx)
    · have hblocked :=
        hstrong x i j k hij hjk hik hx hxi hxj hxk
      exact (tripleEdgeHit_iff_sourceEdgeHit B x (C i ∪ C j ∪ C k)).mp
        ((triple_source_blocked_iff_edgeHit B x (C i) (C j) (C k)).mp
          (Or.inr hblocked))
  · intro hhit x i j k hij hjk hik hx hxi hxj hxk
    have hedge := hhit x i j k hij hjk hik hxi hxj hxk
    have hblocked :=
      (triple_source_blocked_iff_edgeHit B x (C i) (C j) (C k)).mpr
        ((tripleEdgeHit_iff_sourceEdgeHit B x (C i ∪ C j ∪ C k)).mpr hedge)
    rcases hblocked with hxB | hno
    · exact (hx hxB).elim
    · exact hno

theorem strongDoubleOccurrence_iff_noTripleResidual
    {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) :
    strongDoubleOccurrence B C ↔ noTripleResidual B C := by
  constructor
  · intro hstrong x i j k hij hjk hik hx hxi hxj hxk ⟨ρ, hi, hj, hk⟩
    have hiI : i ∈ residualOccurrenceIndices B ρ x C := by
      simp [residualOccurrenceIndices, hx, hxi, hi]
    have hjI : j ∈ residualOccurrenceIndices B ρ x C := by
      simp [residualOccurrenceIndices, hx, hxj, hj]
    have hkI : k ∈ residualOccurrenceIndices B ρ x C := by
      simp [residualOccurrenceIndices, hx, hxk, hk]
    have hlarge : 2 < (residualOccurrenceIndices B ρ x C).card :=
      Finset.two_lt_card.mpr ⟨i, hiI, j, hjI, k, hkI, hij, hik, hjk⟩
    exact (not_lt_of_ge (hstrong ρ x)) hlarge
  · intro hno ρ x
    by_contra hcard
    have hlarge : 2 < (residualOccurrenceIndices B ρ x C).card := by omega
    rcases Finset.two_lt_card.mp hlarge with
      ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
    simp [residualOccurrenceIndices] at hi hj hk
    rcases hi with ⟨hxi, hci, hsi⟩
    rcases hj with ⟨hxj, hcj, hsj⟩
    rcases hk with ⟨hxk, hck, hsk⟩
    exact (hno x i j k hij hjk hik hxi hci hcj hck)
      ⟨ρ, hsi, hsj, hsk⟩

theorem strongDoubleOccurrence_iff_hittingSourceEdges
    {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) :
    strongDoubleOccurrence B C ↔ hitsEverySourceEdge B C :=
  (strongDoubleOccurrence_iff_noTripleResidual B C).trans
    (noTripleResidual_iff_hittingSourceEdges B C)
def hitsSourceEdgeFamily {α : Type} [Fintype α] [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) : Prop :=
  ∀ E ∈ sourceEdgeFamily C, ∃ v ∈ E, v ∈ B

theorem hitsSourceEdgeFamily_iff_hitsEverySourceEdge
    {α : Type} [Fintype α] [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) :
    hitsSourceEdgeFamily B C ↔ hitsEverySourceEdge B C := by
  classical
  constructor
  · intro h x i j k hij hjk hik hxi hxj hxk
    let t : SourceTriple α n := (x, (i, (j, k)))
    have hvalid : sourceTripleValid C t := ⟨hij, hjk, hik, hxi, hxj, hxk⟩
    have hmem : sourceEdge x (C i ∪ C j ∪ C k) ∈ sourceEdgeFamily C := by
      unfold sourceEdgeFamily
      apply Finset.mem_image.mpr
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩, ?_⟩
      rfl
    rcases h (sourceEdge x (C i ∪ C j ∪ C k)) hmem with ⟨v, hvE, hvB⟩
    exact ⟨v, hvE, hvB⟩
  · intro h E hE
    unfold sourceEdgeFamily at hE
    rcases Finset.mem_image.mp hE with ⟨t, ht, rfl⟩
    rcases Finset.mem_filter.mp ht with ⟨_, hvalid⟩
    rcases hvalid with ⟨hij, hjk, hik, hxi, hxj, hxk⟩
    exact h t.1 t.2.1 t.2.2.1 t.2.2.2 hij hjk hik hxi hxj hxk

theorem strongDoubleOccurrence_iff_hittingSourceEdgeFamily
    {α : Type} [Fintype α] [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) :
    strongDoubleOccurrence B C ↔ hitsSourceEdgeFamily B C :=
  (strongDoubleOccurrence_iff_hittingSourceEdges B C).trans
    (hitsSourceEdgeFamily_iff_hitsEverySourceEdge B C).symm


end SourcePreserving

namespace SubsumptionReduction

/-- In subset-based clause subsumption, an empty residual clause removes every
other residual clause. This is the empty-clause step used in the coNP-hardness
gadget; it is independent of any propagation convention. -/
theorem empty_clause_subsumes_all {α : Type} [DecidableEq α]
    (C : Finset α) : (∅ : Finset α) ⊆ C := by
  simp

#print axioms SourcePreserving.exists_assignment_falsifying_uniform_literals
#print axioms SourcePreserving.uniformSigns_iff_falsifiable
#print axioms SourcePreserving.uniformSigns_iff_noConflict
#print axioms SourcePreserving.exists_assignment_three_survive_iff_noConflict
#print axioms SourcePreserving.conflictVariables_card_le_three
#print axioms SourcePreserving.tripleEdgeHit_iff_sourceEdgeHit
#print axioms SourcePreserving.sourceEdge_card_le_four_of_width_three
#print axioms SourcePreserving.triple_source_blocked_iff_edgeHit
#print axioms SourcePreserving.noTripleResidual_iff_hittingSourceEdges
#print axioms SourcePreserving.strongDoubleOccurrence_iff_noTripleResidual
#print axioms SourcePreserving.strongDoubleOccurrence_iff_hittingSourceEdges
#print axioms SourcePreserving.sourceEdgeFamily_card_le
#print axioms SourcePreserving.sourceEdgeFamily_card_le_poly
#print axioms SourcePreserving.sourceTripleCount
#print axioms SourcePreserving.sourceEdgeFamily_rank_four
#print axioms SourcePreserving.hitsSourceEdgeFamily_iff_hitsEverySourceEdge
#print axioms SourcePreserving.strongDoubleOccurrence_iff_hittingSourceEdgeFamily
#print axioms SubsumptionReduction.empty_clause_subsumes_all

end SubsumptionReduction


namespace RankFourSearch

abbrev Hypergraph (α : Type) := Finset (Finset α)

def hits {α : Type} [DecidableEq α] (B : Finset α) (H : Hypergraph α) : Prop :=
  ∀ E ∈ H, ∃ v ∈ E, v ∈ B

def avoidsVertex {α : Type} [DecidableEq α]
    (H : Hypergraph α) (v : α) : Hypergraph α :=
  H.filter fun E => v ∉ E

def rankAtMostFour {α : Type} (H : Hypergraph α) : Prop :=
  ∀ E ∈ H, E.card ≤ 4

inductive SearchTree (α : Type) where
  | leaf : Bool → SearchTree α
  | branch (edge : Finset α) : ({v // v ∈ edge} → SearchTree α) → SearchTree α

def accepts {α : Type} : SearchTree α → Prop
  | .leaf b => b = true
  | .branch _ children => ∃ v, accepts (children v)

def nodesAtDepth {α : Type} : SearchTree α → Nat → Nat
  | _, 0 => 1
  | .leaf _, _ + 1 => 0
  | .branch E children, d + 1 =>
      ∑ v ∈ E.attach, nodesAtDepth (children v) d

def rankFourTree {α : Type} : SearchTree α → Prop
  | .leaf _ => True
  | .branch E children => E.card ≤ 4 ∧ ∀ v, rankFourTree (children v)

def nodeBound (k : Nat) : Nat := ∑ i ∈ Finset.range (k + 1), 4 ^ i

theorem rankFourTree_nodesAtDepth_le {α : Type} (T : SearchTree α)
    (hT : rankFourTree T) (d : Nat) : nodesAtDepth T d ≤ 4 ^ d := by
  induction d generalizing T with
  | zero => simp [nodesAtDepth]
  | succ d ih =>
      cases T with
      | leaf b => simp [nodesAtDepth]
      | branch E children =>
          simp only [rankFourTree] at hT
          rcases hT with ⟨hcard, hchildren⟩
          simp only [nodesAtDepth]
          calc
            ∑ v ∈ E.attach, nodesAtDepth (children v) d ≤
                ∑ v ∈ E.attach, 4 ^ d :=
              Finset.sum_le_sum fun v hv => ih (children v) (hchildren v)
            _ = E.card * 4 ^ d := by simp
            _ ≤ 4 * 4 ^ d := Nat.mul_le_mul_right _ hcard
            _ = 4 ^ d * 4 := by exact Nat.mul_comm _ _
            _ = 4 ^ (d + 1) := by rw [pow_succ]

theorem rankFourTree_nodes_through_depth_le {α : Type} (T : SearchTree α)
    (hT : rankFourTree T) (k : Nat) :
    (∑ d ∈ Finset.range (k + 1), nodesAtDepth T d) ≤ nodeBound k := by
  calc
    _ ≤ ∑ d ∈ Finset.range (k + 1), 4 ^ d :=
      Finset.sum_le_sum fun d hd => rankFourTree_nodesAtDepth_le T hT d
    _ = nodeBound k := rfl

noncomputable def chosenEdge {α : Type} [DecidableEq α]
    (H : Hypergraph α) (hH : H ≠ ∅) : Finset α :=
  Classical.choose (Finset.nonempty_iff_ne_empty.mpr hH)

theorem chosenEdge_mem {α : Type} [DecidableEq α]
    (H : Hypergraph α) (hH : H ≠ ∅) : chosenEdge H hH ∈ H :=
  Classical.choose_spec (Finset.nonempty_iff_ne_empty.mpr hH)

noncomputable def buildSearchTree {α : Type} [DecidableEq α] :
    Nat → Hypergraph α → SearchTree α
  | 0, H => .leaf (decide (H = ∅))
  | k + 1, H =>
      if hH : H = ∅ then .leaf true
      else
        let E := chosenEdge H hH
        .branch E fun v => buildSearchTree k (avoidsVertex H v.1)
theorem buildSearchTree_nodes_zero_of_depth_gt {α : Type} [DecidableEq α]
    (H : Hypergraph α) {k d : Nat} (hkd : k < d) :
    nodesAtDepth (buildSearchTree k H) d = 0 := by
  induction k generalizing H d with
  | zero =>
      cases d with
      | zero => omega
      | succ d => simp [buildSearchTree, nodesAtDepth]
  | succ k ih =>
      cases d with
      | zero => omega
      | succ d =>
          have hkd' : k < d := by omega
          simp only [buildSearchTree]
          split
          · simp [nodesAtDepth]
          · simp only [nodesAtDepth]
            rw [Finset.sum_eq_zero]
            intro v hv
            exact ih (avoidsVertex H v.1) hkd'


theorem buildSearchTree_rankFourTree {α : Type} [DecidableEq α]
    (H : Hypergraph α) (k : Nat) (hH : rankAtMostFour H) :
    rankFourTree (buildSearchTree k H) := by
  induction k generalizing H with
  | zero => simp [buildSearchTree, rankFourTree]
  | succ k ih =>
      simp only [buildSearchTree]
      split
      · simp [rankFourTree]
      · next hne =>
          apply And.intro
          · exact hH (chosenEdge H hne) (chosenEdge_mem H hne)
          · intro v
            apply ih
            intro E hE
            exact hH E ((Finset.mem_filter.mp hE).1)

theorem buildSearchTree_nodes_le {α : Type} [DecidableEq α]
    (H : Hypergraph α) (k : Nat) (hH : rankAtMostFour H) :
    (∑ d ∈ Finset.range (k + 1), nodesAtDepth (buildSearchTree k H) d) ≤
      nodeBound k :=
  rankFourTree_nodes_through_depth_le (buildSearchTree k H)
    (buildSearchTree_rankFourTree H k hH) k

theorem hits_of_empty {α : Type} [DecidableEq α] (H : Hypergraph α) :
    (∃ B, B.card ≤ 0 ∧ hits B H) ↔ H = ∅ := by
  constructor
  · rintro ⟨B, hB, hhit⟩
    have hBzero : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
    by_contra hne
    have hE := Finset.nonempty_iff_ne_empty.mpr hne
    rcases hE with ⟨E, hE⟩
    rcases hhit E hE with ⟨v, hvE, hvB⟩
    simp [hBzero] at hvB
  · intro hH
    subst H
    exact ⟨∅, by simp, by simp [hits]⟩

theorem buildSearchTree_accepts_iff_hits {α : Type} [DecidableEq α]
    (H : Hypergraph α) (k : Nat) :
    accepts (buildSearchTree k H) ↔ ∃ B, B.card ≤ k ∧ hits B H := by
  induction k generalizing H with
  | zero =>
      change (decide (H = ∅) = true) ↔ ∃ B, B.card ≤ 0 ∧ hits B H
      rw [decide_eq_true_eq]
      exact (hits_of_empty H).symm
  | succ k ih =>
      simp only [buildSearchTree]
      split
      · rename_i hH
        simp only [accepts]
        rw [hH]
        constructor
        · intro _
          exact ⟨∅, by simp, by simp [hits]⟩
        · intro _
          trivial
      · rename_i hH
        simp only [accepts]
        change
          (∃ v : {v // v ∈ chosenEdge H hH},
            accepts (buildSearchTree k (avoidsVertex H v.1))) ↔
            ∃ B, B.card ≤ k + 1 ∧ hits B H
        let E := chosenEdge H hH
        have hEmem : E ∈ H := chosenEdge_mem H hH
        constructor
        · rintro ⟨v, hv⟩
          have hsol := (ih (avoidsVertex H v.1)).mp hv
          rcases hsol with ⟨B, hBcard, hBhit⟩
          refine ⟨insert v.1 B, ?_, ?_⟩
          · calc
              (insert v.1 B).card ≤ B.card + 1 := Finset.card_insert_le _ _
              _ ≤ k + 1 := Nat.add_le_add_right hBcard 1
          · intro F hF
            by_cases hvF : v.1 ∈ F
            · exact ⟨v.1, hvF, Finset.mem_insert_self _ _⟩
            · have hF' : F ∈ avoidsVertex H v.1 := by
                simp [avoidsVertex, hF, hvF]
              rcases hBhit F hF' with ⟨w, hwF, hwB⟩
              exact ⟨w, hwF, Finset.mem_insert_of_mem hwB⟩
        · rintro ⟨B, hBcard, hBhit⟩
          rcases hBhit E hEmem with ⟨v, hvE, hvB⟩
          let B' := B.erase v
          have hB'card : B'.card ≤ k := by
            have hcardEq := Finset.card_erase_add_one hvB
            change (B.erase v).card ≤ k
            omega
          have hB'hit : hits B' (avoidsVertex H v) := by
            intro F hF
            rcases hBhit F (Finset.mem_filter.mp hF).1 with ⟨w, hwF, hwB⟩
            have hwne : w ≠ v := by
              intro heq
              subst w
              exact (Finset.mem_filter.mp hF).2 hwF
            exact ⟨w, hwF, Finset.mem_erase.mpr ⟨hwne, hwB⟩⟩
          have hchild : accepts (buildSearchTree k (avoidsVertex H v)) :=
            (ih (avoidsVertex H v)).mpr ⟨B', hB'card, hB'hit⟩
          exact ⟨⟨v, hvE⟩, hchild⟩

#print axioms RankFourSearch.rankFourTree_nodes_through_depth_le
#print axioms RankFourSearch.buildSearchTree_rankFourTree
#print axioms RankFourSearch.buildSearchTree_accepts_iff_hits
#print axioms RankFourSearch.buildSearchTree_nodes_le
#print axioms RankFourSearch.buildSearchTree_nodes_zero_of_depth_gt

end RankFourSearch


namespace SourcePreserving

open RankFourSearch

/-- The finite incidence hypergraph: all valid *source-index* triples are
enumerated first; equal resulting vertex sets may be represented once because
hitting duplicate equal sets is equivalent. Clause indices themselves are not
quotiented, so repeated source clauses remain available at distinct indices. -/
noncomputable def compiledHypergraph {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) : Hypergraph α :=
  sourceEdgeFamily C

def decisionProgram {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) (k : Nat) : Prop :=
  accepts (buildSearchTree k (compiledHypergraph C))

theorem decisionProgram_correct {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) (k : Nat) :
    decisionProgram C k ↔
      ∃ B : Finset α, B.card ≤ k ∧ strongDoubleOccurrence B C := by
  unfold decisionProgram compiledHypergraph
  rw [buildSearchTree_accepts_iff_hits]
  constructor
  · rintro ⟨B, hcard, hhit⟩
    change hitsSourceEdgeFamily B C at hhit
    exact ⟨B, hcard,
      (strongDoubleOccurrence_iff_hittingSourceEdgeFamily B C).mpr hhit⟩
  · rintro ⟨B, hcard, hstrong⟩
    refine ⟨B, hcard, ?_⟩
    change hitsSourceEdgeFamily B C
    exact (strongDoubleOccurrence_iff_hittingSourceEdgeFamily B C).mp hstrong

/-- Explicit unit-scan accounting model, not a bit-complexity claim. N is the
indexed variable-universe size, n the number of source clauses, and L the
number of literal occurrences. Enumerating the N*n^3 tuples tests each tuple
against three width-3 clauses; each emitted edge scans N candidate variables
against three width-3 clauses, giving O(N*n^3 + N^2*n^3) preprocessing scans.
The factor 20 is a coarse allowance for the bounded local tests/list plumbing.
Empty clauses count toward n, so no unconditional n ≤ L assumption is made. -/
def tripleTests (N n : Nat) : Nat := N * n * n * n

def edgeConstructionCost (N n : Nat) : Nat :=
  20 * (N * N * n * n * n + N * n * n * n + 1)

/-- At one search node, scan the current edge list, then for each of at most
four branch vertices filter it; each membership check scans at most four
vertices. Thus 20*(m+1) units cover m current edges. -/
def nodeScanAndUpdateCost (N n : Nat) : Nat :=
  20 * (N * n * n * n + N + 1)

/-- Declared cost envelope (preprocessing plus a full 4-ary search-tree
envelope). This is not an instrumented runtime counter for `run`; the constant
unit-scan interpretation is the explicit accounting above. -/
def totalUnitCost (_L N n k : Nat) : Nat :=
  edgeConstructionCost N n + nodeBound k * nodeScanAndUpdateCost N n

theorem totalUnitCost_literal_bound (L N n k : Nat) (hN : N ≤ L) :
    totalUnitCost L N n k ≤
      20 * (L * L * n * n * n + L * n * n * n + 1) +
        nodeBound k * (20 * (L * n * n * n + L + 1)) := by
  unfold totalUnitCost edgeConstructionCost nodeScanAndUpdateCost
  have hN2 : N * N ≤ L * L := Nat.mul_le_mul hN hN
  have hEdge : N * N * n * n * n ≤ L * L * n * n * n := by
    simpa [Nat.mul_assoc] using
      Nat.mul_le_mul_right (n * n * n) hN2
  have hNn : N * n * n * n ≤ L * n * n * n := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (n * n * n) hN
  have hsum : N * n * n * n + N + 1 ≤
      L * n * n * n + L + 1 := by
    exact Nat.add_le_add_right (Nat.add_le_add hNn hN) 1
  have hprep :
      N * N * n * n * n + N * n * n * n + 1 ≤
        L * L * n * n * n + L * n * n * n + 1 :=
    Nat.add_le_add_right (Nat.add_le_add hEdge hNn) 1
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 20 hprep)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum))

theorem totalUnitCost_clauseBound (L N n k : Nat)
    (hN : N ≤ L) (hn : n ≤ L) :
    totalUnitCost L N n k ≤
      20 * (L * L * L * L * L + L * L * L * L + 1) +
        nodeBound k * (20 * (L * L * L * L + L + 1)) := by
  have hn2 : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have hn3 : n * n * n ≤ L * L * L := by
    calc
      n * n * n = (n * n) * n := by simp [Nat.mul_assoc]
      _ ≤ (L * L) * L := Nat.mul_le_mul hn2 hn
      _ = L * L * L := by simp [Nat.mul_assoc]

  have hterm2 : N * n * n * n ≤ L * L * L * L := by
    calc
      N * n * n * n = N * (n * n * n) := by simp [Nat.mul_assoc]
      _ ≤ L * (L * L * L) := Nat.mul_le_mul hN hn3
      _ = L * L * L * L := by simp [Nat.mul_assoc]
  have hLterm : L * n * n * n ≤ L * L * L * L := by
    calc
      L * n * n * n = L * (n * n * n) := by simp [Nat.mul_assoc]
      _ ≤ L * (L * L * L) := Nat.mul_le_mul_left L hn3
      _ = L * L * L * L := by simp [Nat.mul_assoc]
  have hgeneral := totalUnitCost_literal_bound L N n k hN
  unfold totalUnitCost at hgeneral ⊢
  unfold edgeConstructionCost nodeScanAndUpdateCost at hgeneral ⊢
  calc
    20 * (N * N * n * n * n + N * n * n * n + 1) +
        nodeBound k * (20 * (N * n * n * n + N + 1)) ≤
      20 * (L * L * n * n * n + L * n * n * n + 1) +
        nodeBound k * (20 * (L * n * n * n + L + 1)) := hgeneral
    _ ≤ 20 * (L * L * L * L * L + L * L * L * L + 1) +
        nodeBound k * (20 * (L * L * L * L + L + 1)) := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        exact Nat.add_le_add_right
          (Nat.add_le_add
            (by
              calc
                L * L * n * n * n = (L * L) * (n * n * n) := by simp [Nat.mul_assoc]
                _ ≤ (L * L) * (L * L * L) :=
                  Nat.mul_le_mul_left _ hn3
                _ = L * L * L * L * L := by simp [Nat.mul_assoc])
            hLterm) 1
      · have hbase :
            L * n * n * n + L + 1 ≤
              L * L * L * L + L + 1 :=
          Nat.add_le_add_right (Nat.add_le_add hLterm le_rfl) 1
        calc
          nodeBound k * (20 * (L * n * n * n + L + 1)) ≤
              nodeBound k * (20 * (L * L * L * L + L + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 20 hbase)


theorem sourceTriple_universe_size {α : Type} [Fintype α] (n : Nat) :
    Fintype.card (SourceTriple α n) = Fintype.card α * n * n * n :=
  sourceTripleCount n

theorem sourceHypergraph_edges_bound {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) :
    (compiledHypergraph C).card ≤ Fintype.card α * n * n * n :=
  sourceEdgeFamily_card_le_poly C

theorem sourceHypergraph_rank_four {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α))
    (hwidth : ∀ i, (C i).card ≤ 3) :
    rankAtMostFour (compiledHypergraph C) :=
  sourceEdgeFamily_rank_four C hwidth

theorem search_node_cost_bound {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) (k : Nat)
    (hwidth : ∀ i, (C i).card ≤ 3) :
    (∑ d ∈ Finset.range (k + 1),
      nodesAtDepth (buildSearchTree k (compiledHypergraph C)) d) ≤ nodeBound k :=
  buildSearchTree_nodes_le (compiledHypergraph C) k (sourceHypergraph_rank_four C hwidth)

theorem totalUnitCost_eq_model (L N n k : Nat) :
  totalUnitCost L N n k =
    20 * (N * N * n * n * n + N * n * n * n + 1) +
      nodeBound k * (20 * (N * n * n * n + N + 1)) := rfl

/-- With no source clauses the enumerated hypergraph is empty, so every
parameter budget is accepted (including k = 0). -/
theorem decisionProgram_empty_formula {α : Type} [Fintype α] [DecidableEq α]
    (k : Nat) (C : Fin 0 → Finset (Literal α)) :
    decisionProgram C k := by
  classical
  unfold decisionProgram compiledHypergraph
  rw [buildSearchTree_accepts_iff_hits]
  have hempty : sourceEdgeFamily C = ∅ := by
    ext E
    simp
    intro hE
    unfold sourceEdgeFamily at hE
    rcases Finset.mem_image.mp hE with ⟨t, ht, _⟩
    exact Fin.elim0 t.2.1
  rw [hempty]
  exact ⟨∅, by simp, by simp [hits]⟩

/-- At budget zero the search accepts exactly when there is no source edge. -/
theorem decisionProgram_zero_iff_noEdge {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) :
    decisionProgram C 0 ↔ sourceEdgeFamily C = ∅ := by
  classical
  unfold decisionProgram compiledHypergraph
  rw [buildSearchTree_accepts_iff_hits, hits_of_empty]

/-- Equal clause contents at different source indices remain eligible as
different occurrences: validity depends on index inequality, not clause
inequality. -/
theorem repeated_source_indices_valid {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) (x : α)
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (heq : C i = C j) (ho₁ : containsVariable x (C i))
    (ho₃ : containsVariable x (C k)) :
    sourceTripleValid C (x, (i, (j, k))) := by
  exact ⟨hij, hjk, hik, ho₁, by simpa [heq] using ho₁, ho₃⟩

/-- Geometric branching bound used by the cost model; this does not assert a
bit-complexity bound for Finset operations or Lean's representation. -/
theorem nodeBound_le_geometric (k : Nat) :
    nodeBound k = ∑ i ∈ Finset.range (k + 1), 4 ^ i := rfl

#print axioms SourcePreserving.decisionProgram_correct
#print axioms SourcePreserving.sourceHypergraph_edges_bound
#print axioms SourcePreserving.sourceHypergraph_rank_four
#print axioms SourcePreserving.search_node_cost_bound

-- Explicit enumerators and the DFS program use only List.range, not
-- Finset.toList or Classical.choose.
namespace FinIndexProgram

variable {N : Nat}

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

theorem finList_complete : ∀ n (i : Fin n), i ∈ finList n := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finList]
      · simp only [finList, List.mem_cons]
        right
        apply List.mem_map.mpr
        exact ⟨j, ih j, rfl⟩

def hasLiteral (x : Fin N) (s : Bool)
    (C : Finset (Literal (Fin N))) : Bool :=
  decide (0 < (C.filter fun l => l = (x, s)).card)

theorem hasLiteral_true_iff (x : Fin N) (s : Bool)
    (C : Finset (Literal (Fin N))) :
    hasLiteral x s C = true ↔ (x, s) ∈ C := by
  unfold hasLiteral
  rw [decide_eq_true_eq, Finset.card_pos]
  constructor
  · rintro ⟨l, hl⟩
    rcases Finset.mem_filter.mp hl with ⟨hlC, heq⟩
    simpa [heq] using hlC
  · intro h
    exact ⟨(x, s), Finset.mem_filter.mpr ⟨h, rfl⟩⟩

def contains (x : Fin N) (C : Finset (Literal (Fin N))) : Bool :=
  hasLiteral x false C || hasLiteral x true C

theorem contains_true_iff (x : Fin N) (C : Finset (Literal (Fin N))) :
    contains x C = true ↔ containsVariable x C := by
  constructor
  · intro h
    simp only [contains, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨false, hasLiteral_true_iff x false C |>.mp h⟩
    · exact ⟨true, hasLiteral_true_iff x true C |>.mp h⟩
  · rintro ⟨s, hs⟩
    cases s with
    | false =>
        have h := (hasLiteral_true_iff x false C).mpr hs
        simp [contains, h]
    | true =>
        have h := (hasLiteral_true_iff x true C).mpr hs
        simp [contains, h]

def validTriple {n : Nat} (C : Fin n → Finset (Literal (Fin N)))
    (x : Fin N) (i j k : Fin n) : Bool :=
  decide (i ≠ j) && decide (j ≠ k) && decide (i ≠ k) &&
    contains x (C i) && contains x (C j) && contains x (C k)

theorem validTriple_true_iff {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (x : Fin N)
    (i j k : Fin n) :
    validTriple C x i j k = true ↔ sourceTripleValid C (x, (i, (j, k))) := by
  simp [validTriple, sourceTripleValid, contains_true_iff, and_assoc]

def edge3 (x : Fin N) (C₁ C₂ C₃ : Finset (Literal (Fin N))) :
    List (Fin N) :=
  x :: (finList N).filter fun y =>
    decide (y ≠ x) &&
      (hasLiteral y false C₁ || hasLiteral y false C₂ || hasLiteral y false C₃) &&
      (hasLiteral y true C₁ || hasLiteral y true C₂ || hasLiteral y true C₃)

theorem finList_nodup : ∀ n, (finList n).Nodup := by
  intro n
  induction n with
  | zero => simp [finList]
  | succ n ih =>
      simp only [finList, List.nodup_cons]
      constructor
      · intro h
        rcases List.mem_map.mp h with ⟨a, ha, hzero⟩
        simp at hzero
      · exact ih.map (by
          intro a b hab
          apply Fin.ext
          have hv := congrArg Fin.val hab
          exact Nat.succ.inj hv)

theorem edge3_mem_iff {N : Nat} (x y : Fin N)
    (C₁ C₂ C₃ : Finset (Literal (Fin N))) :
    y ∈ edge3 x C₁ C₂ C₃ ↔
      y ∈ sourceEdge x (C₁ ∪ C₂ ∪ C₃) := by
  have hy : y ∈ finList N := finList_complete N y
  simp [edge3, hy, hasLiteral_true_iff, sourceEdge, conflictVariables,
    Finset.mem_filter, Finset.mem_image] <;> aesop

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => simp [finList]
  | succ n ih => simp [finList, ih]

theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β)
    (c : Nat) (h : ∀ x ∈ xs, (f x).length ≤ c) :
    (xs.flatMap f).length ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ha : (f a).length ≤ c := h a (by simp)
      have htail : ∀ x ∈ xs, (f x).length ≤ c := by
        intro x hx
        exact h x (by simp [hx])
      have hsum := ih htail
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      calc
        (f a).length + (xs.flatMap f).length ≤ c + xs.length * c :=
          Nat.add_le_add ha hsum
        _ = (xs.length + 1) * c := by
          calc
            c + xs.length * c = xs.length * c + c := Nat.add_comm _ _
            _ = xs.length * c + 1 * c := by simp
            _ = (xs.length + 1) * c := (Nat.add_mul _ _ _).symm

def edgesAt {n : Nat} (C : Fin n → Finset (Literal (Fin N)))
    (x : Fin N) : List (List (Fin N)) :=
  (finList n).flatMap fun i =>
    (finList n).flatMap fun j =>
      (finList n).flatMap fun k =>
        if validTriple C x i j k then
          [edge3 x (C i) (C j) (C k)] else []

theorem edgesAt_length_le {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (x : Fin N) :
    (edgesAt C x).length ≤ n * n * n := by
  unfold edgesAt
  have hK (i j : Fin n) :
      ((finList n).flatMap fun k =>
        if validTriple C x i j k then [edge3 x (C i) (C j) (C k)] else []).length ≤ n := by
    have h := flatMap_length_le (finList n)
      (fun k => if validTriple C x i j k then
        [edge3 x (C i) (C j) (C k)] else []) 1 (by
          intro k hk
          split <;> simp)
    simpa [finList_length] using h
  have hJ (i : Fin n) :
      ((finList n).flatMap fun j =>
        (finList n).flatMap fun k =>
          if validTriple C x i j k then
            [edge3 x (C i) (C j) (C k)] else []).length ≤ n * n := by
    have h := flatMap_length_le (finList n)
      (fun j => (finList n).flatMap fun k =>
        if validTriple C x i j k then
          [edge3 x (C i) (C j) (C k)] else []) n (by
            intro j hj
            exact hK i j)
    simpa [finList_length] using h
  have hI := flatMap_length_le (finList n)
    (fun i => (finList n).flatMap fun j =>
      (finList n).flatMap fun k =>
        if validTriple C x i j k then
          [edge3 x (C i) (C j) (C k)] else []) (n * n) (by
            intro i hi
            exact hJ i)
  simpa [finList_length, Nat.mul_assoc] using hI

/-- Ordered List enumeration retains separate source-index triples, even
when their clauses or resulting hyperedges coincide. -/
def enumerateEdges {n : Nat} (C : Fin n → Finset (Literal (Fin N))) :
    List (List (Fin N)) :=
  (finList N).flatMap fun x => edgesAt C x

theorem enumerateEdges_length_le {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) :
    (enumerateEdges C).length ≤ N * n * n * n := by
  unfold enumerateEdges
  have h := flatMap_length_le (finList N) (edgesAt C)
    (n * n * n) (by
      intro x hx
      exact edgesAt_length_le C x)
  simpa [finList_length, Nat.mul_assoc] using h

theorem mem_enumerateEdges_iff {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (E : List (Fin N)) :
    E ∈ enumerateEdges C ↔
      ∃ x i j k, sourceTripleValid C (x, (i, (j, k))) ∧
        E = edge3 x (C i) (C j) (C k) := by
  constructor
  · intro hE
    simp only [enumerateEdges, List.mem_flatMap] at hE
    rcases hE with ⟨x, hx, hAt⟩
    simp only [edgesAt, List.mem_flatMap] at hAt
    rcases hAt with ⟨i, hi, j, hj, k, hk, hlast⟩
    have hvalid : validTriple C x i j k = true := by
      by_contra hfalse
      simp [hfalse] at hlast
    have hsource := (validTriple_true_iff C x i j k).mp hvalid
    refine ⟨x, i, j, k, hsource, ?_⟩
    simpa [hvalid] using hlast
  · rintro ⟨x, i, j, k, hvalid, rfl⟩
    simp only [enumerateEdges, List.mem_flatMap]
    refine ⟨x, finList_complete N x, ?_⟩
    simp only [edgesAt, List.mem_flatMap]
    refine ⟨i, finList_complete n i, j, finList_complete n j,
      k, finList_complete n k, ?_⟩
    have hb := (validTriple_true_iff C x i j k).mpr hvalid
    simp [hb]

def listHits (B : List (Fin N)) (H : List (List (Fin N))) : Prop :=
  ∀ E ∈ H, ∃ v ∈ E, v ∈ B

def memberBool {α : Type} [DecidableEq α] (v : α) : List α → Bool
  | [] => false
  | w :: ws => decide (w = v) || memberBool v ws

theorem memberBool_eq_true {α : Type} [DecidableEq α]
    (v : α) (xs : List α) : memberBool v xs = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [memberBool]
  | cons w xs ih =>
      change (decide (w = v) || memberBool v xs) = true ↔ v ∈ w :: xs
      rw [Bool.or_eq_true, decide_eq_true_eq, ih]
      simp [List.mem_cons, eq_comm]

theorem findSome?_isSome_iff {α β : Type} (xs : List α)
    (f : α → Option β) :
    (xs.findSome? f).isSome ↔ ∃ a ∈ xs, (f a).isSome := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      cases hfa : f a <;> simp [List.findSome?, hfa, ih]

theorem length_filter_le {α : Type} (xs : List α) (p : α → Prop)
    [DecidablePred p] : (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      by_cases hp : p a <;> simp [List.filter_cons, hp, ih] <;> omega

theorem length_filter_ne_lt {α : Type} [DecidableEq α]
    (xs : List α) (v : α) (hv : v ∈ xs) :
    (xs.filter fun w => w ≠ v).length < xs.length := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
      simp only [List.mem_cons] at hv
      by_cases heq : a = v
      · subst a
        have hle := length_filter_le xs (fun w => w ≠ v)
        simp [List.filter_cons] at hle ⊢
        omega
      · have hvtail : v ∈ xs := by
          rcases hv with h | h
          · exact (heq h.symm).elim
          · exact h
        have hlt := ih hvtail
        simp [List.filter_cons, heq]
        omega

theorem hitBranch_iff {α : Type} [DecidableEq α]
    (k : Nat) (E : List α) (H : List (List α)) :
    (∃ B : List α, B.length ≤ k + 1 ∧
      (∀ F ∈ E :: H, ∃ v ∈ F, v ∈ B)) ↔
    ∃ v ∈ E, ∃ B : List α, B.length ≤ k ∧
      (∀ F ∈ H.filter (fun F => !(memberBool v F)),
        ∃ w ∈ F, w ∈ B) := by
  constructor
  · rintro ⟨B, hlen, hhit⟩
    have hE : ∃ v ∈ E, v ∈ B := hhit E (by simp)
    rcases hE with ⟨v, hvE, hvB⟩
    let B' := B.filter fun w => w ≠ v
    have hBlen : B'.length ≤ k := by
      have hlt := length_filter_ne_lt B v hvB
      have hlt' : B'.length < B.length := by simpa [B'] using hlt
      omega
    refine ⟨v, hvE, B', hBlen, ?_⟩
    intro F hF
    have hFmem : F ∈ H := (List.mem_filter.mp hF).1
    have hvF : v ∉ F := by
      intro hv
      have hb := (List.mem_filter.mp hF).2
      have hm := (memberBool_eq_true v F).mpr hv
      simp [hm] at hb
    rcases hhit F (by simp [hFmem]) with ⟨w, hwF, hwB⟩
    have hwne : w ≠ v := by
      intro heq
      subst w
      exact hvF hwF
    refine ⟨w, hwF, ?_⟩
    simp [B', List.mem_filter, hwne, hwB]
  · rintro ⟨v, hvE, B, hlen, hhit⟩
    refine ⟨v :: B, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro F hF
      simp only [List.mem_cons] at hF
      rcases hF with rfl | hFH
      · exact ⟨v, by simp [hvE], by simp⟩
      · by_cases hvF : v ∈ F
        · exact ⟨v, hvF, by simp⟩
        · have hfilter : F ∈ H.filter (fun G => !(memberBool v G)) := by
            apply List.mem_filter.mpr
            cases hm : memberBool v F with
            | false => exact ⟨hFH, by simp [hm]⟩
            | true =>
                exact False.elim (hvF ((memberBool_eq_true v F).mp hm))
          rcases hhit F hfilter with ⟨w, hwF, hwB⟩
          exact ⟨w, hwF, by simp [hwB]⟩

def enumeratedFinsetEdges {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) : Finset (Finset (Fin N)) :=
  (enumerateEdges C).toFinset.image List.toFinset

theorem list_toFinset_card_le {α : Type} [DecidableEq α] (xs : List α) :
    xs.toFinset.card ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      by_cases hx : x ∈ xs
      · have hle : xs.toFinset.card ≤ xs.length + 1 :=
          Nat.le_trans ih (Nat.le_succ _)
        simpa [List.toFinset_cons, hx] using hle
      · simp [List.toFinset_cons, hx, ih]

theorem listHits_iff_finsetHits {α : Type} [DecidableEq α]
    (B : List α) (H : List (List α)) :
    (∀ E ∈ H, ∃ v ∈ E, v ∈ B) ↔
      RankFourSearch.hits B.toFinset (H.toFinset.image List.toFinset) := by
  constructor
  · intro h E hE
    rcases Finset.mem_image.mp hE with ⟨el, hel, hEq⟩
    have hel' : el ∈ H := by simpa using hel
    rcases h el hel' with ⟨v, hvE, hvB⟩
    refine ⟨v, ?_, ?_⟩
    · have hvFin : v ∈ el.toFinset := by simpa using hvE
      rw [hEq] at hvFin
      exact hvFin
    · simpa using hvB
  · intro h el hel
    have hmem : el.toFinset ∈ H.toFinset.image List.toFinset := by
      apply Finset.mem_image.mpr
      exact ⟨el, by simpa using hel, rfl⟩
    rcases h el.toFinset hmem with ⟨v, hvE, hvB⟩
    refine ⟨v, ?_, ?_⟩
    · simpa using hvE
    · simpa using hvB

theorem edge3_toFinset_eq (x : Fin N)
    (C₁ C₂ C₃ : Finset (Literal (Fin N))) :
    (edge3 x C₁ C₂ C₃).toFinset = sourceEdge x (C₁ ∪ C₂ ∪ C₃) := by
  ext y
  simp [edge3_mem_iff]

theorem edge3_length_le_four {N : Nat}
    (x : Fin N) (C₁ C₂ C₃ : Finset (Literal (Fin N)))
    (hw₁ : C₁.card ≤ 3) (hw₂ : C₂.card ≤ 3) (hw₃ : C₃.card ≤ 3)
    (ho₁ : containsVariable x C₁) (ho₂ : containsVariable x C₂)
    (ho₃ : containsVariable x C₃) :
    (edge3 x C₁ C₂ C₃).length ≤ 4 := by
  have hnd : (edge3 x C₁ C₂ C₃).Nodup := by
    unfold edge3
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      rcases List.mem_filter.mp hmem with ⟨_, hcond⟩
      simp at hcond
    · exact (finList_nodup N).filter _
  have hcard :
      (edge3 x C₁ C₂ C₃).length =
        (edge3 x C₁ C₂ C₃).toFinset.card := by
    exact (List.toFinset_card_of_nodup hnd).symm
  rw [hcard, edge3_toFinset_eq]
  exact sourceEdge_card_le_four_of_width_three x C₁ C₂ C₃
    hw₁ hw₂ hw₃ ho₁ ho₂ ho₃

theorem enumeratedFinsetEdges_eq_sourceEdgeFamily {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) :
    enumeratedFinsetEdges C = sourceEdgeFamily C := by
  classical
  ext E
  constructor
  · intro hE
    rcases Finset.mem_image.mp hE with ⟨el, hel, hEq⟩
    have hmem : el ∈ enumerateEdges C := by simpa using hel
    rcases (mem_enumerateEdges_iff C el).mp hmem with
      ⟨x, i, j, k, hvalid, rfl⟩
    subst E
    apply Finset.mem_image.mpr
    refine ⟨(x, (i, (j, k))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩, ?_⟩
    exact (edge3_toFinset_eq x (C i) (C j) (C k)).symm
  · intro hE
    unfold sourceEdgeFamily at hE
    rcases Finset.mem_image.mp hE with ⟨t, ht, rfl⟩
    rcases Finset.mem_filter.mp ht with ⟨_, hvalid⟩
    rcases t with ⟨x, i, j, k⟩
    have hmem : edge3 x (C i) (C j) (C k) ∈ enumerateEdges C :=
      (mem_enumerateEdges_iff C _).mpr ⟨x, i, j, k, hvalid, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨edge3 x (C i) (C j) (C k), ?_, ?_⟩
    · simpa using hmem
    exact edge3_toFinset_eq x (C i) (C j) (C k)

def search : Nat → List (List (Fin N)) → Option (List (Fin N))
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, [] => some []
  | k + 1, E :: H =>
      E.findSome? fun v =>
        (search k (H.filter fun F => !(memberBool v F))).map fun B => v :: B





theorem search_accepts_iff (k : Nat) (H : List (List (Fin N))) :
    (search k H).isSome ↔
      ∃ B : List (Fin N), B.length ≤ k ∧ listHits B H := by
  induction k generalizing H with
  | zero =>
      cases H with
      | nil => simp [search, listHits]
      | cons E H => simp [search, listHits]
  | succ k ih =>
      cases H with
      | nil =>
          constructor
          · intro _
            exact ⟨[], by simp, by simp [listHits]⟩
          · intro _
            simp [search]
      | cons E H =>
          simp only [search, findSome?_isSome_iff, Option.isSome_map]
          simp_rw [ih]
          simp only [listHits]
          rw [← hitBranch_iff]

def run {n : Nat} (C : Fin n → Finset (Literal (Fin N))) (k : Nat) :
    Option (List (Fin N)) :=
  search k (enumerateEdges C)


def worstCalls : Nat → List (List (Fin N)) → Nat
  | 0, _ => 1
  | k + 1, [] => 1
  | k + 1, E :: H =>
      1 + (E.map fun v => worstCalls k
        (H.filter fun F => !(memberBool v F))).sum


theorem nodeBound_step (k : Nat) :
    nodeBound (k + 1) = nodeBound k + 4 ^ (k + 1) := by
  simp [nodeBound, Finset.sum_range_succ]

theorem nodeBound_succ (k : Nat) :
    nodeBound (k + 1) = 1 + 4 * nodeBound k := by
  induction k with
  | zero => simp [nodeBound]
  | succ k ih =>
      calc
        nodeBound (k + 2) = nodeBound (k + 1) + 4 ^ (k + 2) :=
          nodeBound_step (k + 1)
        _ = (1 + 4 * nodeBound k) + 4 ^ (k + 2) := by rw [ih]
        _ = 1 + 4 * (nodeBound k + 4 ^ (k + 1)) := by
          rw [pow_succ]
          omega
        _ = 1 + 4 * nodeBound (k + 1) := by rw [← nodeBound_step k]

theorem nodeBound_le_twice_pow (k : Nat) :
    nodeBound k ≤ 2 * 4 ^ k := by
  have hplus : nodeBound k + 1 ≤ 2 * 4 ^ k := by
    induction k with
    | zero => simp [nodeBound]
    | succ k ih =>
        rw [nodeBound_succ, Nat.pow_succ]
        omega
  omega

theorem list_sum_map_le {α : Type} (xs : List α) (f : α → Nat)
    (c : Nat) (h : ∀ x ∈ xs, f x ≤ c) :
    (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ha : f a ≤ c := h a (by simp)
      have htail : ∀ x ∈ xs, f x ≤ c := by
        intro x hx
        exact h x (by simp [hx])
      have hsum := ih htail
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        f a + (xs.map f).sum ≤ c + xs.length * c :=
          Nat.add_le_add ha hsum
        _ = (xs.length + 1) * c := by
          calc
            c + xs.length * c = xs.length * c + c := Nat.add_comm _ _
            _ = xs.length * c + 1 * c := by simp
            _ = (xs.length + 1) * c := (Nat.add_mul _ _ _).symm

theorem nodeBound_pos (k : Nat) : 1 ≤ nodeBound k := by
  induction k with
  | zero => simp [nodeBound]
  | succ k ih =>
      rw [nodeBound_succ]
      omega

theorem worstCalls_le_nodeBound (k : Nat) (H : List (List (Fin N)))
    (hrank : ∀ E ∈ H, E.length ≤ 4) :
    worstCalls k H ≤ nodeBound k := by
  induction k generalizing H with
  | zero =>
      simp [worstCalls, nodeBound]
  | succ k ih =>
      cases H with
      | nil =>
          simp [worstCalls]
          exact nodeBound_pos (k + 1)
      | cons E H =>
          have hE : E.length ≤ 4 := hrank E (by simp)
          have htail : ∀ F ∈ H, F.length ≤ 4 := by
            intro F hF
            exact hrank F (by simp [hF])
          simp only [worstCalls]
          calc
            1 + (E.map fun v => worstCalls k
                (H.filter fun F => !(memberBool v F))).sum
                ≤ 1 + E.length * nodeBound k := by
                  apply Nat.add_le_add_left
                  apply list_sum_map_le
                  intro v hv
                  exact ih _ (by
                    intro F hF
                    exact htail F (List.mem_filter.mp hF).1)
            _ ≤ 1 + 4 * nodeBound k :=
              Nat.add_le_add_left
                (Nat.mul_le_mul_right _ hE) _
            _ = nodeBound (k + 1) := (nodeBound_succ k).symm

theorem enumerateEdges_rank_four {n : Nat}
    (C : Fin n → Finset (Literal (Fin N)))
    (hwidth : ∀ i, (C i).card ≤ 3) :
    ∀ E ∈ enumerateEdges C, E.length ≤ 4 := by
  intro E hE
  rcases (mem_enumerateEdges_iff C E).mp hE with
    ⟨x, i, j, k, hvalid, rfl⟩
  rcases hvalid with ⟨_, _, _, ho₁, ho₂, ho₃⟩
  exact edge3_length_le_four x (C i) (C j) (C k)
    (hwidth i) (hwidth j) (hwidth k) ho₁ ho₂ ho₃

theorem worstCalls_enumerate_le_nodeBound {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (k : Nat)
    (hwidth : ∀ i, (C i).card ≤ 3) :
    worstCalls k (enumerateEdges C) ≤ nodeBound k :=
  worstCalls_le_nodeBound k (enumerateEdges C) (enumerateEdges_rank_four C hwidth)

/-- Cost envelope specialized to the concrete enumerator/search. `worstCalls`
counts the entire possible four-way recursion tree, hence bounds the actual
short-circuiting search's call tree; the scan/update charge remains the
declared unit-cost model, not Lean-verified machine instructions. -/
def runCostModel {n : Nat} (C : Fin n → Finset (Literal (Fin N)))
    (k N : Nat) : Nat :=
  edgeConstructionCost N n +
    nodeScanAndUpdateCost N n * worstCalls k (enumerateEdges C)

theorem runCostModel_bound {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (k N : Nat)
    (hwidth : ∀ i, (C i).card ≤ 3) :
    runCostModel C k N ≤ totalUnitCost 0 N n k := by
  have hcalls := worstCalls_enumerate_le_nodeBound C k hwidth
  unfold runCostModel totalUnitCost
  have hmul := Nat.mul_le_mul_left (nodeScanAndUpdateCost N n) hcalls
  simpa [Nat.mul_comm] using
    Nat.add_le_add_left hmul (edgeConstructionCost N n)

theorem runCostModel_literalBound {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (k L : Nat)
    (hwidth : ∀ i, (C i).card ≤ 3) (hN : N ≤ L) :
    runCostModel C k N ≤
      20 * (L * L * n * n * n + L * n * n * n + 1) +
        nodeBound k * (20 * (L * n * n * n + L + 1)) := by
  exact (runCostModel_bound C k N hwidth).trans
    (totalUnitCost_literal_bound L N n k hN)

theorem runCostModel_clauseBound {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (k L : Nat)
    (hwidth : ∀ i, (C i).card ≤ 3) (hN : N ≤ L) (hn : n ≤ L) :
    runCostModel C k N ≤
      20 * (L * L * L * L * L + L * L * L * L + 1) +
        nodeBound k * (20 * (L * L * L * L + L + 1)) := by
  exact (runCostModel_bound C k N hwidth).trans
    (totalUnitCost_clauseBound L N n k hN hn)

theorem run_enumeration_length_bound {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) :
    (enumerateEdges C).length ≤ N * n * n * n :=
  enumerateEdges_length_le C

theorem run_empty_formula {N : Nat} {k : Nat}
    (C : Fin 0 → Finset (Literal (Fin N))) :
    run C k = some [] := by
  have hempty : enumerateEdges C = [] := by
    simp [enumerateEdges, edgesAt, finList]
  rw [run, hempty]
  cases k <;> rfl

theorem run_zero_iff_no_enumerated_edge {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) :
    (run C 0).isSome ↔ enumerateEdges C = [] := by
  unfold run
  cases h : enumerateEdges C with
  | nil => simp [search, h]
  | cons E H => simp [search, h]


theorem run_correct_for_enumerated_edges {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (k : Nat) :
    (run C k).isSome ↔
      ∃ B : List (Fin N), B.length ≤ k ∧ listHits B (enumerateEdges C) :=
  search_accepts_iff k (enumerateEdges C)

theorem run_strongDoubleOccurrence_iff {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) (k : Nat) :
    (run C k).isSome ↔
      ∃ B : Finset (Fin N), B.card ≤ k ∧ strongDoubleOccurrence B C := by
  rw [run_correct_for_enumerated_edges]
  constructor
  · rintro ⟨B, hlen, hhit⟩
    have hfinite := (listHits_iff_finsetHits B (enumerateEdges C)).mp hhit
    have hsource : hitsSourceEdgeFamily B.toFinset C := by
      change RankFourSearch.hits B.toFinset (sourceEdgeFamily C)
      rw [← enumeratedFinsetEdges_eq_sourceEdgeFamily C]
      exact hfinite
    refine ⟨B.toFinset, (list_toFinset_card_le B).trans hlen, ?_⟩
    exact (strongDoubleOccurrence_iff_hittingSourceEdgeFamily B.toFinset C).mpr hsource
  · rintro ⟨B, hcard, hstrong⟩
    have hsource := (strongDoubleOccurrence_iff_hittingSourceEdgeFamily B C).mp hstrong
    have hfinite : RankFourSearch.hits B (enumeratedFinsetEdges C) := by
      change RankFourSearch.hits B (sourceEdgeFamily C) at hsource
      rw [← enumeratedFinsetEdges_eq_sourceEdgeFamily C] at hsource
      exact hsource
    have hlist : listHits B.toList (enumerateEdges C) := by
      apply (listHits_iff_finsetHits B.toList (enumerateEdges C)).mpr
      simpa [enumeratedFinsetEdges] using hfinite
    refine ⟨B.toList, ?_, hlist⟩
    simpa using hcard

theorem run_zero_iff_noSourceEdge {n : Nat}
    (C : Fin n → Finset (Literal (Fin N))) :
    (run C 0).isSome ↔ sourceEdgeFamily C = ∅ := by
  rw [run_strongDoubleOccurrence_iff, ← decisionProgram_correct,
    decisionProgram_zero_iff_noEdge]

#print axioms FinIndexProgram.search_accepts_iff
#print axioms FinIndexProgram.run_strongDoubleOccurrence_iff
#print axioms FinIndexProgram.run_correct_for_enumerated_edges
#print axioms FinIndexProgram.finList
#print axioms FinIndexProgram.contains
#print axioms FinIndexProgram.validTriple
#print axioms FinIndexProgram.edgesAt
#print axioms FinIndexProgram.enumerateEdges
#print axioms FinIndexProgram.search
#print axioms FinIndexProgram.run
#print axioms FinIndexProgram.run_strongDoubleOccurrence_iff
#print axioms FinIndexProgram.runCostModel_clauseBound
#print axioms FinIndexProgram.nodeBound_le_twice_pow

end FinIndexProgram

end SourcePreserving

/-- Public release definition: the finite source-conflict hyperedge family. -/
noncomputable def P06_ExecutableSourceBackdoorModelReady {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (SourcePreserving.Literal α)) :
    Finset (Finset α) := SourcePreserving.sourceEdgeFamily C


