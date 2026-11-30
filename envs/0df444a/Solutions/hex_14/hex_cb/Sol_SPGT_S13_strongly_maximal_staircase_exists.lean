-- Prove2me | solution 1 for SPGT.S13.strongly_maximal_staircase_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:40.234279+00:00
-- url     : https://prove2.me/submissions/62b9d2e8-c1d4-4835-b805-ddb8ceb3248e

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase

open SPGT StrongPerfectGraph.OddPrism

theorem S13A_hd_ne_last' {α : Type*} {L : List α} {x y : α} (hn : L.Nodup) (hl : 2 ≤ L.length)
    (hx : L.head? = some x) (hy : L.getLast? = some y) : x ≠ y := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
  simp only [Option.some.injEq] at hx hy
  subst hx hy
  intro e
  have := (hn.getElem_inj_iff).mp e
  omega

theorem S13A_staircase {V : Type*} (G : SimpleGraph V) (hP : SPGT.ContainsLongOddPrism G) :
    ∃ (A C B : Set V) (r : List V), IsStaircase G A C B r := by
  obtain ⟨P, ⟨hpr, i0, hi0⟩, hodd⟩ := hP
  have h4 : 4 ≤ (P i0).length := by
    obtain ⟨k, hk⟩ := hodd i0; omega
  have hex : ∀ i, ∃ x y, (P i).head? = some x ∧ (P i).getLast? = some y := by
    intro i
    have h2 := (hpr.1 i).2
    refine ⟨(P i)[0], (P i)[(P i).length - 1], ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  choose h l hh hl using hex
  have memh : ∀ i, h i ∈ P i := fun i => List.mem_of_mem_head? (hh i)
  have meml : ∀ i, l i ∈ P i := fun i => List.mem_of_getLast? (hl i)
  have hd : ∀ i j, i ≠ j → ∀ x, x ∈ P i → x ∉ P j := hpr.2.1
  have hdl : ∀ i, h i ≠ l i := fun i =>
    S13A_hd_ne_last' (hpr.1 i).1.2.1 (hpr.1 i).2 (hh i) (hl i)
  have cross : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j,
      (G.Adj x y ↔ (x = h i ∧ y = h j) ∨ (x = l i ∧ y = l j)) := by
    intro i j hij x hx y hy
    rw [hpr.2.2 i j hij x hx y hy, hh i, hh j, hl i, hl j]
    simp [eq_comm]
  -- the same vertex in two paths forces the same index
  have same : ∀ i j x, x ∈ P i → x ∈ P j → i = j := by
    intro i j x hi hj
    by_contra e; exact hd i j e x hi hj
  have other : ∀ p, ∃ q, q ≠ i0 ∧ q ≠ p := by
    intro p; fin_cases i0 <;> fin_cases p <;> first
      | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  have hnonempty : ∃ p, p ≠ i0 := by
    obtain ⟨q, hq, -⟩ := other i0; exact ⟨q, hq⟩
  set A : Set V := {x | ∃ p, p ≠ i0 ∧ x = h p} with hA
  set B : Set V := {x | ∃ p, p ≠ i0 ∧ x = l p} with hB
  set C : Set V := {x | ∃ p, p ≠ i0 ∧ x ∈ P p ∧ x ≠ h p ∧ x ≠ l p} with hC
  have memA : ∀ p, p ≠ i0 → ∀ x ∈ P p, (x ∈ A ↔ x = h p) := by
    intro p hp x hx
    constructor
    · rintro ⟨q, -, rfl⟩
      rw [same _ _ _ hx (memh q)]
    · rintro rfl; exact ⟨p, hp, rfl⟩
  have memB : ∀ p, p ≠ i0 → ∀ x ∈ P p, (x ∈ B ↔ x = l p) := by
    intro p hp x hx
    constructor
    · rintro ⟨q, -, rfl⟩
      rw [same _ _ _ hx (meml q)]
    · rintro rfl; exact ⟨p, hp, rfl⟩
  have memC : ∀ p, p ≠ i0 → ∀ x ∈ P p, x ≠ h p → x ≠ l p → x ∈ C :=
    fun p hp x hx h1 h2 => ⟨p, hp, hx, h1, h2⟩
  have locABC : ∀ s ∈ A ∪ B ∪ C, ∃ p, p ≠ i0 ∧ s ∈ P p := by
    intro s hs
    rcases hs with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, hx, -, -⟩
    · exact ⟨p, hp, memh p⟩
    · exact ⟨p, hp, meml p⟩
    · exact ⟨p, hp, hx⟩
  have notABC : ∀ x ∈ P i0, x ∉ A ∪ B ∪ C := by
    intro x hx hs
    obtain ⟨p, hp, hxp⟩ := locABC x hs
    exact hp (same _ _ _ hxp hx)
  -- rungs and steps
  have rung : ∀ p, p ≠ i0 → IsRung G A C B (P p) := by
    intro p hp
    exact ⟨(hpr.1 p).1, h p, l p, hh p, hl p, ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩,
      fun x hx h1 h2 => memC p hp x hx h1 h2⟩
  have dsrung : ∀ p, p ≠ i0 → StrongPerfectGraph.DoubleSplit.IsRung G A C B (P p) := by
    intro p hp
    exact ⟨(hpr.1 p).1, h p, l p, hh p, hl p, memA p hp, memB p hp,
      fun x hx h1 h2 => memC p hp x hx h1 h2⟩
  have step : ∀ p q, p ≠ i0 → q ≠ i0 → p ≠ q → IsStep G A C B (P p) (P q) := by
    intro p q hp hq hpq
    refine ⟨rung p hp, rung q hq, fun x hx => hd p q hpq x hx, ?_⟩
    intro x hx y hy
    rw [cross p q hpq x hx y hy, hh p, hh q, hl p, hl q]
    simp [eq_comm]
  have inStep : ∀ v ∈ A ∪ B ∪ C, ∃ r₁ r₂, IsStep G A C B r₁ r₂ ∧ (v ∈ r₁ ∨ v ∈ r₂) := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := locABC v hv
    obtain ⟨q, hq, hqp⟩ := other p
    exact ⟨P p, P q, step p q hp hq (Ne.symm hqp), Or.inl hvp⟩
  have strip : StrongPerfectGraph.DoubleSplit.IsStrip G A C B := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨p, -, rfl⟩ ⟨q, -, e⟩
      have := same _ _ _ (memh p) (e ▸ meml q); subst this
      exact hdl p e
    · rw [Set.disjoint_left]
      rintro x ⟨p, -, rfl⟩ ⟨q, -, hx, h1, -⟩
      have := same _ _ _ (memh p) hx; subst this
      exact h1 rfl
    · rw [Set.disjoint_left]
      rintro x ⟨p, -, rfl⟩ ⟨q, -, hx, -, h2⟩
      have := same _ _ _ (meml p) hx; subst this
      exact h2 rfl
    · obtain ⟨p, hp⟩ := hnonempty; exact ⟨h p, p, hp, rfl⟩
    · obtain ⟨p, hp⟩ := hnonempty; exact ⟨l p, p, hp, rfl⟩
    · intro v hv
      obtain ⟨p, hp, hvp⟩ := locABC v hv
      exact ⟨P p, dsrung p hp, hvp⟩
  have stepconn : IsStepConnected G A C B := by
    refine ⟨strip, inStep, ?_, ?_⟩
    · intro X Y ⟨x, hx⟩ ⟨y, hy⟩ hXY hU
      have hxA : x ∈ A := hU ▸ Or.inl hx
      have hyA : y ∈ A := hU ▸ Or.inr hy
      obtain ⟨p, hp, rfl⟩ := hxA
      obtain ⟨q, hq, rfl⟩ := hyA
      have hpq : p ≠ q := by
        rintro rfl; exact Set.disjoint_left.mp hXY hx hy
      exact ⟨P p, P q, step p q hp hq hpq, ⟨h p, hx, hh p⟩, ⟨h q, hy, hh q⟩⟩
    · intro X Y ⟨x, hx⟩ ⟨y, hy⟩ hXY hU
      have hxB : x ∈ B := hU ▸ Or.inl hx
      have hyB : y ∈ B := hU ▸ Or.inr hy
      obtain ⟨p, hp, rfl⟩ := hxB
      obtain ⟨q, hq, rfl⟩ := hyB
      have hpq : p ≠ q := by
        rintro rfl; exact Set.disjoint_left.mp hXY hx hy
      exact ⟨P p, P q, step p q hp hq hpq, ⟨l p, hx, hl p⟩, ⟨l q, hy, hl q⟩⟩
  -- the banister
  have farInt : ∀ x ∈ P i0, x ≠ h i0 → x ≠ l i0 → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := by
    intro x hx h1 h2 s hs hadj
    obtain ⟨p, hp, hsp⟩ := locABC s hs
    rcases (cross i0 p (Ne.symm hp) x hx s hsp).mp hadj with e | e
    · exact h1 e.1
    · exact h2 e.1
  have leftStar : IsLeftStar G A C B (h i0) := by
    refine ⟨notABC _ (memh i0), ?_, ?_⟩
    · rintro a ⟨p, hp, rfl⟩
      exact (cross i0 p (Ne.symm hp) _ (memh i0) _ (memh p)).mpr (Or.inl ⟨rfl, rfl⟩)
    · intro x hx hadj
      have hxs : x ∈ A ∪ B ∪ C := by
        rcases hx with hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      obtain ⟨p, hp, hxp⟩ := locABC x hxs
      rcases (cross i0 p (Ne.symm hp) _ (memh i0) x hxp).mp hadj with e | e
      · rcases hx with ⟨q, -, rfl⟩ | ⟨q, -, hxq, h1, -⟩
        · have := same _ _ _ hxp (meml q); subst this; exact hdl p e.2.symm
        · have : q = p := same _ _ _ hxq hxp
          subst this; exact h1 e.2
      · exact hdl i0 e.1
  have rightStar : IsRightStar G A C B (l i0) := by
    refine ⟨notABC _ (meml i0), ?_, ?_⟩
    · rintro b ⟨p, hp, rfl⟩
      exact (cross i0 p (Ne.symm hp) _ (meml i0) _ (meml p)).mpr (Or.inr ⟨rfl, rfl⟩)
    · intro x hx hadj
      have hxs : x ∈ A ∪ B ∪ C := by
        rcases hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
      obtain ⟨p, hp, hxp⟩ := locABC x hxs
      rcases (cross i0 p (Ne.symm hp) _ (meml i0) x hxp).mp hadj with e | e
      · exact hdl i0 e.1.symm
      · rcases hx with ⟨q, -, rfl⟩ | ⟨q, -, hxq, -, h2⟩
        · have := same _ _ _ hxp (memh q); subst this; exact hdl p e.2
        · have : q = p := same _ _ _ hxq hxp
          subst this; exact h2 e.2
  refine ⟨A, C, B, P i0, stepconn, ⟨(hpr.1 i0).1, notABC, h i0, l i0, hh i0, hl i0,
    leftStar, rightStar, farInt⟩, by omega⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hP : SPGT.ContainsLongOddPrism G) :
    (∃ (A C B : Set V) (r : List V),
        StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase G A C B r) ∨
      ∃ (A C B : Set V) (r : List V),
        StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase Gᶜ A C B r := by
  classical
  let Q : ℕ → Prop := fun n => ∃ H : SimpleGraph V, (H = G ∨ H = Gᶜ) ∧
    ∃ (A C B : Set V) (r : List V), IsStaircase H A C B r ∧ (A ∪ B ∪ C).ncard = n
  have hbound : ∀ n, Q n → n ≤ Fintype.card V := by
    rintro n ⟨H, -, A, C, B, r, -, rfl⟩
    have := Set.ncard_le_card (A ∪ B ∪ C)
    rwa [Nat.card_eq_fintype_card] at this
  let s : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter Q
  obtain ⟨A0, C0, B0, r0, h0⟩ := S13A_staircase G hP
  have hne : s.Nonempty := ⟨(A0 ∪ B0 ∪ C0).ncard, by
    simp only [s, Finset.mem_filter, Finset.mem_range]
    have hq : Q (A0 ∪ B0 ∪ C0).ncard := ⟨G, Or.inl rfl, A0, C0, B0, r0, h0, rfl⟩
    exact ⟨by have := hbound _ hq; omega, hq⟩⟩
  have hmax : ∀ n, Q n → n ≤ s.max' hne := by
    intro n hn
    apply Finset.le_max'
    simp only [s, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hbound _ hn; omega, hn⟩
  have hQN : Q (s.max' hne) := by
    have := Finset.max'_mem s hne
    simp only [s, Finset.mem_filter] at this
    exact this.2
  obtain ⟨H, hH, A, C, B, r, hst, hcard⟩ := hQN
  have bigger : ∀ H' : SimpleGraph V, (H' = G ∨ H' = Gᶜ) →
      ¬ ∃ (A' C' B' : Set V) (r' : List V), IsStaircase H' A' C' B' r' ∧
        A ∪ B ∪ C ⊂ A' ∪ B' ∪ C' := by
    rintro H' hH' ⟨A', C', B', r', hst', hss⟩
    have hlt := Set.ncard_lt_ncard hss
    have := hmax _ ⟨H', hH', A', C', B', r', hst', rfl⟩
    omega
  have hsm : IsStronglyMaximalStaircase H A C B r := by
    refine ⟨⟨hst, ?_⟩, Or.inr ?_⟩
    · rintro ⟨A', C', B', r', hst', -, -, -, hss⟩
      exact bigger H hH ⟨A', C', B', r', hst', hss⟩
    · apply bigger
      rcases hH with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (compl_compl _)
  rcases hH with rfl | rfl
  · exact Or.inl ⟨A, C, B, r, hsm⟩
  · exact Or.inr ⟨A, C, B, r, hsm⟩
