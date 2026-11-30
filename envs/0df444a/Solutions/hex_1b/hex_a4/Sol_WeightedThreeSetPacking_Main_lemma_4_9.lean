-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:50:21.602552+00:00
-- url     : https://prove2.me/submissions/4f88dec2-df47-4c82-a223-09c4f42fd1f3

import Definitions.hex_22.hex_4e.Def_WeightedThreeSetPacking_Main_Repairs

open WeightedThreeSetPacking.Main
open Classical

namespace L49Aux

theorem foldl_max_ge {α : Type} (f : α → ℝ) (l : List α) :
    ∀ b : ℝ, b ≤ l.foldl (fun best P => max best (f P)) b ∧
      ∀ P ∈ l, f P ≤ l.foldl (fun best P => max best (f P)) b := by
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b (f x))
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · exact le_trans (le_max_right _ _) h1
    · exact h2 P hP

theorem foldl_best {α : Type} (g : α → ℝ) (l : List α) :
    ∀ b : α, (g b ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) ∧
      (∀ X ∈ l, g X ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) ∧
      (l.foldl (fun best X => if g best < g X then X else best) b = b ∨
        l.foldl (fun best X => if g best < g X then X else best) b ∈ l) := by
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    set b' := if g b < g x then x else b with hb'
    obtain ⟨h1, h2, h3⟩ := ih b'
    simp only [List.foldl_cons]
    have hbb' : g b ≤ g b' ∧ g x ≤ g b' := by
      rw [hb']; split_ifs with h
      · exact ⟨h.le, le_rfl⟩
      · exact ⟨le_rfl, not_lt.mp h⟩
    refine ⟨le_trans hbb'.1 h1, ?_, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX
      · exact le_trans hbb'.2 h1
      · exact h2 X hX
    · rcases h3 with h3 | h3
      · rw [h3, hb']; split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h3)

variable {V : Type} [Fintype V] [DecidableEq V]

theorem gain_le_auxWeight (D : Analysis V) (sets : V → Finset ℕ) (X : Finset V)
    (hX : X ∈ repairCandidates D) :
    gain D X ≤ auxiliaryWeight D sets (groundUnion sets X) := by
  unfold auxiliaryWeight representative
  apply (foldl_best (gain D) _ ∅).2.1 X
  rw [List.mem_mergeSort, List.mem_filter]
  exact ⟨Finset.mem_toList.mpr hX, by simp⟩

theorem neighbors_empty (D : Analysis V) (Y : Finset V) : neighbors D ∅ Y = ∅ := by
  unfold neighbors; ext y; simp

theorem claw_facts (D : Analysis V) (hvalid : ValidAnalysis D) (v : V) (hv : v ∈ D.A)
    (hpos : 0 < mass D (claw D v) - mass D (neighbors D (claw D v) D.A)) :
    claw D v ∈ repairCandidates D := by
  obtain ⟨hw, hA, hO, hdegO, hdegA, hcen⟩ := hvalid
  have hmemclaw : ∀ o, o ∈ claw D v ↔ o ∈ D.O ∧ D.center o = v := by
    intro o; unfold claw; simp
  -- claw disjoint from A
  have hnotA : ∀ o ∈ claw D v, o ∉ D.A := by
    intro o ho hoA
    obtain ⟨hoO, hco⟩ := (hmemclaw o).1 ho
    have hc := (hcen o hoO).1
    rw [hco] at hc
    unfold neighbors at hc
    simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left] at hc
    have hvo : v = o := by
      rcases hc.2 with h | h
      · exact h
      · by_contra hne; exact hA o hoA v hv (Ne.symm hne) h
    subst hvo
    -- claw = {v}
    have hcl : claw D v = {v} := by
      ext o'
      rw [hmemclaw, Finset.mem_singleton]
      constructor
      · rintro ⟨ho'O, hco'⟩
        have hc' := (hcen o' ho'O).1
        rw [hco'] at hc'
        unfold neighbors at hc'
        simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left] at hc'
        rcases hc'.2 with h | h
        · exact h.symm
        · by_contra hne; exact hO o' ho'O v hoO hne h
      · rintro rfl; exact ⟨hoO, hco⟩
    have hN : neighbors D (claw D v) D.A = {v} := by
      rw [hcl]; unfold neighbors; ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨hy, h | h⟩
        · exact h
        · by_contra hne; exact hA v hv y hy (Ne.symm hne) h
      · rintro rfl; exact ⟨hv, Or.inl rfl⟩
    rw [hN, hcl] at hpos; simp at hpos
  unfold repairCandidates
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_, ?_, ?_, hpos⟩
  · intro o ho; simp [hnotA o ho]
  · intro u hu w' hw' hne; exact hO u ((hmemclaw u).1 hu).1 w' ((hmemclaw w').1 hw').1 hne
  · rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    intro h; rw [h, neighbors_empty] at hpos; simp [mass] at hpos
  · refine le_trans (Finset.card_le_card ?_) (hdegA v hv)
    intro o ho
    obtain ⟨hoO, hco⟩ := (hmemclaw o).1 ho
    have hc := (hcen o hoO).1
    rw [hco] at hc
    unfold neighbors at hc ⊢
    simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left] at hc ⊢
    refine ⟨hoO, ?_⟩
    rcases hc.2 with h | h
    · exact absurd (h ▸ hv) (hnotA o ho)
    · exact Or.inr h.symm

end L49Aux

open L49Aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D)
    (sets : V → Finset ℕ) (hsets : Represents D sets) :
    residualTotal D ≤ auxiliaryOptimum D sets := by
  set g : V → ℝ := fun v => mass D (claw D v) - mass D (neighbors D (claw D v) D.A) with hg
  set Ap := D.A.filter (fun v => 0 < g v) with hAp
  have hcand : ∀ v ∈ Ap, claw D v ∈ repairCandidates D := by
    intro v hv
    rw [hAp, Finset.mem_filter] at hv
    exact claw_facts D hvalid v hv.1 hv.2
  have hO := hvalid.2.2.1
  -- disjointness of unions
  have hdisj : ∀ v ∈ Ap, ∀ v' ∈ Ap, v ≠ v' →
      Disjoint (groundUnion sets (claw D v)) (groundUnion sets (claw D v')) := by
    intro v _ v' _ hne
    unfold groundUnion
    rw [Finset.disjoint_biUnion_left]
    intro o ho
    rw [Finset.disjoint_biUnion_right]
    intro o' ho'
    unfold claw at ho ho'
    rw [Finset.mem_filter] at ho ho'
    have hoo' : o ≠ o' := by
      intro h; apply hne; rw [← ho.2, ← ho'.2, h]
    have hnadj := hO o ho.1 o' ho'.1 hoo'
    by_contra hnd
    exact hnadj ((hsets.2.2 o o').2 ⟨hoo', hnd⟩)
  have hne : ∀ v ∈ Ap, (groundUnion sets (claw D v)).Nonempty := by
    intro v hv
    have hc := hcand v hv
    unfold repairCandidates at hc
    rw [Finset.mem_filter] at hc
    obtain ⟨o, ho⟩ : (claw D v).Nonempty := by
      rw [← Finset.card_pos]; exact hc.2.2.1
    obtain ⟨x, hx⟩ := (hsets.2.1 o).1
    exact ⟨x, by unfold groundUnion; exact Finset.mem_biUnion.mpr ⟨o, ho, hx⟩⟩
  have hinj : Set.InjOn (fun v => groundUnion sets (claw D v)) (Ap : Set V) := by
    intro v hv v' hv' heq
    by_contra hvv
    have hd := hdisj v hv v' hv' hvv
    simp only at heq
    rw [heq, disjoint_self, Finset.bot_eq_empty] at hd
    have := hne v' hv'
    rw [hd] at this; simp at this
  set P := Ap.image (fun v => groundUnion sets (claw D v)) with hP
  have hPmatch : HyperMatchDelay.Batching.IsMatching (auxiliaryFamily D sets) P := by
    constructor
    · intro U hU
      rw [hP, Finset.mem_image] at hU
      obtain ⟨v, hv, rfl⟩ := hU
      unfold auxiliaryFamily
      exact Finset.mem_image_of_mem _ (hcand v hv)
    · intro U hU U' hU' hUU
      rw [Finset.mem_coe, hP, Finset.mem_image] at hU hU'
      obtain ⟨v, hv, rfl⟩ := hU
      obtain ⟨v', hv', rfl⟩ := hU'
      have : v ≠ v' := by rintro rfl; exact hUU rfl
      exact hdisj v hv v' hv' this
  have hres : residualTotal D = ∑ v ∈ Ap, g v := by
    unfold residualTotal WeightedThreeSetPacking.Main.residual
    rw [hAp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    simp only [hg]
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.mp h)
  have hweight : ∑ v ∈ Ap, g v ≤
      HyperMatchDelay.Batching.weight (auxiliaryWeight D sets) P := by
    unfold HyperMatchDelay.Batching.weight
    rw [hP, Finset.sum_image hinj]
    apply Finset.sum_le_sum
    intro v hv
    exact gain_le_auxWeight D sets _ (hcand v hv)
  have hopt : HyperMatchDelay.Batching.weight (auxiliaryWeight D sets) P ≤
      auxiliaryOptimum D sets := by
    unfold auxiliaryOptimum
    apply (foldl_max_ge _ _ 0).2
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powerset]
    exact ⟨hPmatch.1, by simpa using hPmatch⟩
  rw [hres]; exact le_trans hweight hopt
