-- Prove2me | solution 1 for P06_SourceBackdoorRankFour
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T08:44:39.158755+00:00
-- url     : https://prove2.me/submissions/2fa40556-9e14-49f5-b63a-390af378bb8c

import Definitions.hex_53.hex_2a.Def_P06_SourceBackdoorModel

namespace SourcePreserving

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

end SourcePreserving

theorem solution {α : Type} [DecidableEq α] {n : ℕ}
    (B : Finset α) (C : Fin n → Finset (SourcePreserving.Literal α)) :
    (SourcePreserving.strongDoubleOccurrence B C ↔
      SourcePreserving.hitsEverySourceEdge B C) ∧
    (∀ (x : α) (i j k : Fin n),
      (C i).card ≤ 3 → (C j).card ≤ 3 → (C k).card ≤ 3 →
      SourcePreserving.containsVariable x (C i) →
      SourcePreserving.containsVariable x (C j) →
      SourcePreserving.containsVariable x (C k) →
      (SourcePreserving.sourceEdge x (C i ∪ C j ∪ C k)).card ≤ 4) := by
  constructor
  · exact SourcePreserving.strongDoubleOccurrence_iff_hittingSourceEdges B C
  · intro x i j k hi hj hk hxi hxj hxk
    exact SourcePreserving.sourceEdge_card_le_four_of_width_three x (C i) (C j) (C k)
      hi hj hk hxi hxj hxk

#print axioms solution
