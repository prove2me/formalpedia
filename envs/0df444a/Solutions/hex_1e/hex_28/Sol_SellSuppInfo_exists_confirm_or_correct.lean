-- Prove2me | solution 1 for SellSuppInfo.exists_confirm_or_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:58:37.99089+00:00
-- url     : https://prove2.me/submissions/9b4182df-c531-4258-a90e-d490922ba91e

import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect

open SellSuppInfo
open MeasureTheory

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (a : Set (Ω × unitInterval) → A) (π : Signal Ω) :
    ∃ σ : Signal Ω, IsConfirmOrCorrect D a π σ := by
  classical
  let R := Revent D a π
  let W := Wevent D a π
  let B := WeventAt D a π
  have hr : SectionsMeasurable R := by
    intro ω
    have eqn : sec R ω = ⋃ s ∈ π.msgs.filter (fun s => a s = D.aStar ω), sec s ω := by
      ext x
      simp [R,sec,Revent,and_left_comm,and_comm]
    rw [eqn]
    exact Finset.measurableSet_biUnion _ fun s hs =>
      (π.isPartition.1 s (Finset.mem_filter.mp hs).1).2 ω
  have hb (b : A) : SectionsMeasurable (B b) := by
    intro ω
    by_cases h : D.aStar ω = b
    · have eqn : sec (B b) ω = (sec R ω)ᶜ := by ext x; simp [B,WeventAt,Wevent,sec,h,R]
      exact eqn ▸ (hr ω).compl
    · simp [B,WeventAt,sec,h]
  let P := (Finset.univ.image B).filter Set.Nonempty
  have parts : ∀ p ∈ P, ∃ b, p = B b := by
    intro p hp
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    exact ⟨b,rfl⟩
  have part : IsPartitionOf P W := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      exact ⟨(Finset.mem_filter.mp hp).2,by obtain ⟨b,rfl⟩ := parts p hp; exact hb b⟩
    · intro p hp q hq hn
      obtain ⟨b,rfl⟩ := parts p hp
      obtain ⟨c,rfl⟩ := parts q hq
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hn (congrArg B (hx.2.symm.trans hy.2))
    · ext x
      simp only [Set.mem_iUnion,exists_prop]
      constructor
      · rintro ⟨p,hp,hx⟩
        obtain ⟨b,rfl⟩ := parts p hp
        exact hx.1
      · intro hx
        have hm : x ∈ B (D.aStar x.1) := ⟨hx,rfl⟩
        exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,x,hm⟩,hm⟩
  let S := (insert R P).filter Set.Nonempty
  have sig : IsPartitionOf S Set.univ := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hp
      refine ⟨hn,?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hr
      · exact (part.1 p hi).2
    · intro p hp q hq hn
      have dis (q) (hq : q ∈ P) : Disjoint R q := by
        obtain ⟨b,rfl⟩ := parts q hq
        exact Set.disjoint_left.mpr fun _ hx hy => hy.1 hx
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hp).1 with rfl|hp
      · rcases Finset.mem_insert.mp (Finset.mem_filter.mp hq).1 with rfl|hq
        · exact (hn rfl).elim
        · exact dis _ hq
      · rcases Finset.mem_insert.mp (Finset.mem_filter.mp hq).1 with rfl|hq
        · exact (dis _ hp).symm
        · exact part.2.1 hp hq hn
    · apply Set.eq_univ_of_forall
      intro x
      simp only [Set.mem_iUnion,exists_prop]
      by_cases hx : x ∈ R
      · exact ⟨R,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,x,hx⟩,hx⟩
      · have hw : x ∈ W := hx
        rw [← part.2.2] at hw
        simp only [Set.mem_iUnion,exists_prop] at hw
        obtain ⟨p,hp,hm⟩ := hw
        exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hp,x,hm⟩,hm⟩
  refine ⟨⟨S,sig⟩,P,part,Or.inr (fun p hp => ?_),?_⟩
  · obtain ⟨b,rfl⟩ := parts p hp
    exact ⟨b,Set.Subset.rfl⟩
  · ext p
    simp [S,R,Set.nonempty_iff_ne_empty]
