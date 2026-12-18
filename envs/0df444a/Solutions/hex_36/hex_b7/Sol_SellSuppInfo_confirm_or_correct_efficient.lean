-- Prove2me | solution 1 for SellSuppInfo.confirm_or_correct_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:01:01.66663+00:00
-- url     : https://prove2.me/submissions/03371897-8b9f-4556-9696-a037a05079d4

import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
open SellSuppInfo MeasureTheory
open scoped BigOperators
variable {Ω A : Type*} [Fintype Ω] [Fintype A]
private theorem sum_inter (π : Signal Ω) (s : Set (Ω × unitInterval))
    (hs : SectionsMeasurable s) (ω : Ω) :
    ∑ p ∈ π.msgs, condProb (s ∩ p) ω = condProb s ω := by
  let f := fun p : Set (Ω × unitInterval) => sec (s ∩ p) ω
  have dis : (π.msgs : Set _).PairwiseDisjoint f := by
    intro p hp q hq hn
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (π.isPartition.2.1 hp hq hn) hx.2 hy.2
  have eqn : ⋃ p ∈ π.msgs, f p = sec s ω := by
    ext x
    have hall := Set.eq_univ_iff_forall.mp π.isPartition.2.2 (ω,x)
    simp only [Set.mem_iUnion,exists_prop] at hall ⊢
    obtain ⟨p,hp,hx⟩ := hall
    exact ⟨fun ⟨_,_,h⟩ => h.1,fun h => ⟨p,hp,h,hx⟩⟩
  change (∑ p ∈ π.msgs, volume.real (f p)) = volume.real (sec s ω)
  rw [← eqn,measureReal_biUnion_finset dis (fun p hp => (hs ω).inter ((π.isPartition.1 p hp).2 ω))]

private theorem total (π : Signal Ω) (ω : Ω) : ∑ p ∈ π.msgs, condProb p ω = 1 := by
  have h := sum_inter π Set.univ (fun _ => MeasurableSet.univ) ω
  simpa [condProb,sec] using h

private theorem best_le (D : DecisionProblem Ω A) (ω : Ω) (b : A) :
    D.u b ω ≤ D.u (D.aStar ω) ω := by
  by_cases h : b = D.aStar ω
  · rw [h]
  · exact (D.aStar_unique _ _ h).le

private theorem cell_value (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval))
    (b : A) (h : ∀ x ∈ s, D.aStar x.1 = b) :
    msgValue D s = ∑ ω, D.μ0 ω * condProb s ω * D.u (D.aStar ω) ω := by
  haveI : Nonempty A := ⟨b⟩
  apply le_antisymm
  · apply ciSup_le
    intro c
    exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (best_le D _ _)
      (mul_nonneg (D.μ0_pos _).le ENNReal.toReal_nonneg)
  · apply le_trans _ (le_ciSup (Set.finite_range (payoffAt D s)).bddAbove b)
    apply Finset.sum_le_sum
    intro ω _
    by_cases he : (sec s ω).Nonempty
    · obtain ⟨x,hx⟩ := he
      rw [h (ω,x) hx]
    · rw [condProb,Set.not_nonempty_iff_eq_empty.mp he]
      simp

private theorem same_msg (π : Signal Ω) {p q : Set (Ω × unitInterval)}
    (hp : p ∈ π.msgs) (hq : q ∈ π.msgs) {x} (hx : x ∈ p) (hy : x ∈ q) : p = q := by
  by_contra hn
  exact Set.disjoint_left.mp (π.isPartition.2.1 hp hq hn) hx hy

theorem solution (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A)
    (π σ : Signal Ω) (hc : IsConfirmOrCorrect D a π σ) : Ujoin D σ π = Ubar D := by
  classical
  obtain ⟨P,hP,href,hmsgs⟩ := hc
  have cell (p) (hp : p ∈ σ.msgs) (s) (hs : s ∈ π.msgs) :
      ∃ b : A, ∀ x ∈ p ∩ s, D.aStar x.1 = b := by
    have hm : p ∈ (σ.msgs : Set _) := hp
    rw [hmsgs] at hm
    rcases hm.1 with rfl|hp'
    · refine ⟨a s,fun x hx => ?_⟩
      obtain ⟨t,ht,hxt,ha⟩ := hx.1
      rwa [← same_msg π ht hs hxt hx.2,eq_comm]
    · have wrong (x) (hx : x ∈ p ∩ s) : D.aStar x.1 ≠ a s := by
        have hw : x ∈ Wevent D a π := hP.2.2 ▸ Set.mem_iUnion₂.mpr ⟨p,hp',hx.1⟩
        exact fun eq => hw ⟨s,hs,hx.2,eq.symm⟩
      rcases href with htwo|href
      · obtain ⟨b,_,hu⟩ := (Nat.card_eq_two_iff' (a s)).mp (by rwa [Nat.card_eq_fintype_card])
        exact ⟨b,fun x hx => hu _ (wrong x hx)⟩
      · obtain ⟨b,hb⟩ := href p hp'
        exact ⟨b,fun x hx => (hb hx.1).2⟩
  unfold Ujoin Ubar
  calc
    _ = ∑ p ∈ σ.msgs, ∑ s ∈ π.msgs, ∑ ω, D.μ0 ω * condProb (p ∩ s) ω * D.u (D.aStar ω) ω := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨b,hb⟩ := cell p hp s hs
      exact cell_value D _ b hb
    _ = ∑ p ∈ σ.msgs, ∑ ω, D.μ0 ω * condProb p ω * D.u (D.aStar ω) ω := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [← Finset.sum_mul,← Finset.mul_sum,sum_inter π p (σ.isPartition.1 p hp).2]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [← Finset.sum_mul,← Finset.mul_sum,total,mul_one]
