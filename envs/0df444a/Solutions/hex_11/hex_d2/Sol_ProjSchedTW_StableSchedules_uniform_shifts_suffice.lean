-- Prove2me | solution 1 for ProjSchedTW.StableSchedules.uniform_shifts_suffice
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:06:23.722007+00:00
-- url     : https://prove2.me/submissions/3be6da29-3201-4723-bd99-ba864f0a95b8

import Mathlib
import Definitions.hex_1a.hex_9b.Def_ProjSchedTW_StableSchedules_Project
import Definitions.hex_e6.hex_6d.Def_ProjSchedTW_StableSchedules_Shifts
set_option autoImplicit false
namespace USH
open ProjSchedTW.StableSchedules

variable {n : ℕ} {K : Type}

lemma exists_small {ι : Type} [Finite ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  obtain ⟨i, hi⟩ := Finite.exists_min f
  exact ⟨f i, hf i, hi⟩

lemma res_feas (P : Project n K) {S T : Fin (n+2) → ℝ} (hS : S ∈ resourceFeasibleSet P)
    (hT0 : T 0 = 0) (hT : ∀ i, 0 ≤ T i) (hO : scheduleOrder P S ⊆ scheduleOrder P T) :
    T ∈ resourceFeasibleSet P := by
  classical
  refine ⟨hT0, hT, fun k t ht => ?_⟩
  by_cases hne : (activeSet P T t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P T t) S hne
    have hmem : ∀ i, i ∈ activeSet P T t ↔ T i ≤ t ∧ t < T i + (P.p i : ℝ) := by
      intro i; simp [activeSet]
    have hsub : activeSet P T t ⊆ activeSet P S (S m) := by
      intro i hi
      have hi' := (hmem i).1 hi
      have hm' := (hmem m).1 hm
      have h2 : i ∈ activeSet P S (S m) ↔ S i ≤ S m ∧ S m < S i + (P.p i : ℝ) := by
        simp [activeSet]
      rw [h2]
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him
        have : (0:ℝ) < P.p i := by linarith [hi'.1, hi'.2]
        linarith
      · by_contra hcon
        push_neg at hcon
        have hmem2 : (i, m) ∈ scheduleOrder P S := ⟨him, hcon⟩
        have h4 := hO hmem2
        have h3 : T i + (P.p i : ℝ) ≤ T m := h4.2
        linarith [hi'.2, hm'.1]
    calc usage P T k t = ∑ i ∈ activeSet P T t, P.r i k := rfl
      _ ≤ ∑ i ∈ activeSet P S (S m), P.r i k := Finset.sum_le_sum_of_subset hsub
      _ = usage P S k (S m) := rfl
      _ ≤ P.R k := hS.2.2 k (S m) (hS.2.1 m)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [usage, hne]

lemma left_uniform (P : Project n K) {S S' : Fin (n+2) → ℝ} (hS : S ∈ feasibleSet P)
    (hS' : S' ∈ feasibleSet P) (hle : S' ≤ S) (hne : S' ≠ S)
    (hm : scheduleOrder P S ⊆ scheduleOrder P S' ∨ scheduleOrder P S' ⊆ scheduleOrder P S) :
    ∃ S2, S2 ∈ feasibleSet P ∧ S2 ≤ S ∧ S2 ≠ S ∧ IsUniformShift S S2 ∧
      (scheduleOrder P S ⊆ scheduleOrder P S2 ∨ scheduleOrder P S2 ⊆ scheduleOrder P S) ∧
      (scheduleOrder P S ⊆ scheduleOrder P S' → scheduleOrder P S ⊆ scheduleOrder P S2) := by
  classical
  have hex : ∃ i, S' i < S i := by
    by_contra h
    push_neg at h
    exact hne (funext fun i => le_antisymm (hle i) (h i))
  obtain ⟨ε, hε, hεle⟩ := exists_small
    (fun i => if S' i < S i then S i - S' i else (1:ℝ)) (by
      intro i
      split_ifs with h
      · linarith
      · exact one_pos)
  let z : Fin (n+2) → ℝ := fun i => if S' i < S i then 1 else 0
  let S2 : Fin (n+2) → ℝ := fun i => S i - ε * z i
  have hcase : ∀ i, (S' i < S i ∧ S2 i = S i - ε ∧ S' i ≤ S2 i) ∨ (S2 i = S i ∧ S' i = S i) := by
    intro i
    by_cases h : S' i < S i
    · left
      have := hεle i
      simp only [h, if_true] at this
      refine ⟨h, ?_, ?_⟩
      · simp [S2, z, h]
      · simp [S2, z, h]; linarith
    · right
      refine ⟨by simp [S2, z, h], le_antisymm (hle i) (not_lt.1 h)⟩
  have hA : ∀ i j, S j - S i ≤ S2 j - S2 i ∨ S' j - S' i ≤ S2 j - S2 i := by
    intro i j
    rcases hcase i with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> rcases hcase j with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · left; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hB : ∀ i j, S2 j - S2 i ≤ S j - S i ∨ S2 j - S2 i ≤ S' j - S' i := by
    intro i j
    rcases hcase i with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> rcases hcase j with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · left; linarith
    · right; linarith
    · left; linarith
    · left; linarith
  have h1 : ∀ i, S' i ≤ S2 i := fun i => by
    rcases hcase i with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> linarith
  have h2 : ∀ i, S2 i ≤ S i := fun i => by
    rcases hcase i with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> linarith
  have hup : scheduleOrder P S ⊆ scheduleOrder P S' → scheduleOrder P S ⊆ scheduleOrder P S2 := by
    intro hu e he
    have he' := hu he
    refine ⟨he.1, ?_⟩
    rcases hA e.1 e.2 with h | h
    · linarith [he.2]
    · linarith [he'.2]
  have hdn : scheduleOrder P S' ⊆ scheduleOrder P S → scheduleOrder P S' ⊆ scheduleOrder P S2 ∧
      scheduleOrder P S2 ⊆ scheduleOrder P S := by
    intro hd
    constructor
    · intro e he
      have he' := hd he
      refine ⟨he.1, ?_⟩
      rcases hA e.1 e.2 with h | h
      · linarith [he'.2]
      · linarith [he.2]
    · intro e he
      have : e ∈ scheduleOrder P S ∨ e ∈ scheduleOrder P S' := by
        rcases hB e.1 e.2 with h | h
        · left; exact ⟨he.1, by linarith [he.2]⟩
        · right; exact ⟨he.1, by linarith [he.2]⟩
      rcases this with h | h
      · exact h
      · exact hd h
  have hS20 : S2 0 = 0 := by
    rcases hcase 0 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
    · exfalso; have := hS.1.1; have := hS'.1.1; linarith
    · rw [a1]; exact hS.1.1
  have hS2nn : ∀ i, 0 ≤ S2 i := fun i => le_trans (hS'.1.2.1 i) (h1 i)
  have htime : S2 ∈ timeFeasibleSet P := by
    refine ⟨hS20, hS2nn, fun e he => ?_⟩
    have a := hS.1.2.2 e he
    have b := hS'.1.2.2 e he
    rcases hA e.1 e.2 with h | h <;> linarith
  have hfeas : S2 ∈ feasibleSet P := by
    refine ⟨htime, ?_⟩
    rcases hm with hu | hd
    · exact res_feas P hS.2 hS20 hS2nn (hup hu)
    · exact res_feas P hS'.2 hS20 hS2nn (hdn hd).1
  have hne2 : S2 ≠ S := by
    intro h
    obtain ⟨i, hi⟩ := hex
    rcases hcase i with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
    · have := congrFun h i; linarith
    · linarith
  refine ⟨S2, hfeas, h2, hne2, ⟨hne2, z, ?_, -ε, by linarith, ?_⟩, ?_, hup⟩
  · intro i; simp only [z]; split_ifs <;> simp
  · funext i; simp [S2]
  · rcases hm with hu | hd
    · exact Or.inl (hup hu)
    · exact Or.inr (hdn hd).2

lemma core (P : Project n K) {S S' S'' : Fin (n+2) → ℝ} (hS : S ∈ feasibleSet P)
    (hS' : S' ∈ feasibleSet P) (hS'' : S'' ∈ feasibleSet P) {lam : ℝ} (hl : lam < 0)
    (hlam : ∀ i, S'' i - S i = lam * (S' i - S i)) (hpos : ∃ i, S i < S' i)
    (hm' : scheduleOrder P S ⊆ scheduleOrder P S' ∨ scheduleOrder P S' ⊆ scheduleOrder P S)
    (hm'' : scheduleOrder P S ⊆ scheduleOrder P S'' ∨ scheduleOrder P S'' ⊆ scheduleOrder P S) :
    ∃ T1 T2, T1 ∈ feasibleSet P ∧ T2 ∈ feasibleSet P ∧ IsUniformShift S T1 ∧ IsUniformShift S T2 ∧
      AreOpposite S T1 T2 ∧ scheduleOrder P T1 ⊆ scheduleOrder P S ∧
      scheduleOrder P T2 ⊆ scheduleOrder P S ∧
      (scheduleOrder P S ⊆ scheduleOrder P S' → scheduleOrder P S ⊆ scheduleOrder P T1) ∧
      (scheduleOrder P S ⊆ scheduleOrder P S'' → scheduleOrder P S ⊆ scheduleOrder P T2) := by
  classical
  obtain ⟨m, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+2)))
    (fun i => S' i - S i) ⟨0, Finset.mem_univ _⟩
  obtain ⟨i0, hi0⟩ := hpos
  have hc : 0 < S' m - S m := lt_of_lt_of_le (by linarith) (hmax i0 (Finset.mem_univ _))
  set c : ℝ := S' m - S m with hcdef
  have hdle : ∀ i, S' i - S i ≤ c := fun i => hmax i (Finset.mem_univ _)
  obtain ⟨z, hz⟩ : ∃ z : Fin (n+2) → ℝ, ∀ i, z i = if S' i - S i = c then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hz1 : ∀ i, S' i - S i = c → z i = 1 := fun i h => by rw [hz, if_pos h]
  have hz0 : ∀ i, S' i - S i ≠ c → z i = 0 := fun i h => by rw [hz, if_neg h]
  have hzb : ∀ i, z i = 0 ∨ z i = 1 := fun i => by
    by_cases h : S' i - S i = c
    · exact Or.inr (hz1 i h)
    · exact Or.inl (hz0 i h)
  have hS''nn : ∀ i, 0 ≤ S'' i := hS''.1.2.1
  have hmin : 0 < min 1 (-lam) := lt_min one_pos (by linarith)
  obtain ⟨ε, hε, hεle⟩ := exists_small
    (Sum.elim (fun i : Fin (n+2) => if S' i - S i = c then S i else (c - (S' i - S i)) * min 1 (-lam))
      (fun e : Fin (n+2) × Fin (n+2) =>
        if S e.2 < S e.1 + (P.p e.1 : ℝ) then (S e.1 + (P.p e.1 : ℝ) - S e.2) / 2 else 1)) (by
    rintro (i | e)
    · simp only [Sum.elim_inl]
      split_ifs with h
      · have h1 := hlam i
        have h2 := hS''nn i
        have h3 : S'' i = S i + lam * c := by rw [← h]; linarith
        nlinarith
      · have : S' i - S i < c := lt_of_le_of_ne (hdle i) h
        exact mul_pos (by linarith) hmin
    · simp only [Sum.elim_inr]
      split_ifs with h
      · linarith
      · exact one_pos)
  have hεS : ∀ i, S' i - S i = c → ε ≤ S i := fun i h => by
    have := hεle (Sum.inl i)
    simpa [h] using this
  have hεgap : ∀ i, S' i - S i ≠ c → ε ≤ c - (S' i - S i) ∧ ε ≤ -lam * (c - (S' i - S i)) := by
    intro i h
    have := hεle (Sum.inl i)
    simp only [Sum.elim_inl, if_neg h] at this
    have hlt : 0 < c - (S' i - S i) := by
      have := lt_of_le_of_ne (hdle i) h; linarith
    constructor
    · nlinarith [min_le_left 1 (-lam)]
    · nlinarith [min_le_right 1 (-lam)]
  have hεord : ∀ i j, S j < S i + (P.p i : ℝ) → S j - S i - (P.p i : ℝ) + ε < 0 := by
    intro i j h
    have := hεle (Sum.inr (i, j))
    simp only [Sum.elim_inr, if_pos h] at this
    linarith
  -- key difference lemmas
  have K1 : ∀ i j (w : ℝ), w ≤ S' j - S' i → w ≤ S j - S i →
      w ≤ (S j + ε * z j) - (S i + ε * z i) := by
    intro i j w h1 h2
    by_cases hj : S' j - S j = c
    · rw [hz1 j hj]
      by_cases hi : S' i - S i = c
      · rw [hz1 i hi]; linarith
      · rw [hz0 i hi]; linarith
    · rw [hz0 j hj]
      by_cases hi : S' i - S i = c
      · rw [hz1 i hi]
        have := (hεgap j hj).1
        linarith
      · rw [hz0 i hi]; linarith
  have K2 : ∀ i j (w : ℝ), w ≤ S'' j - S'' i → w ≤ S j - S i →
      w ≤ (S j - ε * z j) - (S i - ε * z i) := by
    intro i j w h1 h2
    have e1 := hlam i
    have e2 := hlam j
    by_cases hj : S' j - S j = c
    · rw [hz1 j hj]
      by_cases hi : S' i - S i = c
      · rw [hz1 i hi]; linarith
      · rw [hz0 i hi]
        have := (hεgap i hi).2
        nlinarith
    · rw [hz0 j hj]
      by_cases hi : S' i - S i = c
      · rw [hz1 i hi]; linarith
      · rw [hz0 i hi]; linarith
  have hz00 : z 0 = 0 := by
    apply hz0
    have a := hS'.1.1; have b := hS.1.1
    rw [a, b]; linarith
  obtain ⟨T1, hT1⟩ : ∃ T : Fin (n+2) → ℝ, ∀ i, T i = S i + ε * z i := ⟨_, fun _ => rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : Fin (n+2) → ℝ, ∀ i, T i = S i - ε * z i := ⟨_, fun _ => rfl⟩
  have zn : ∀ i, 0 ≤ z i := fun i => by rcases hzb i with h | h <;> rw [h] <;> norm_num
  have zl : ∀ i, z i ≤ 1 := fun i => by rcases hzb i with h | h <;> rw [h] <;> norm_num
  have T10 : T1 0 = 0 := by rw [hT1, hz00, hS.1.1]; ring
  have T20 : T2 0 = 0 := by rw [hT2, hz00, hS.1.1]; ring
  have T1nn : ∀ i, 0 ≤ T1 i := fun i => by
    rw [hT1]; nlinarith [hS.1.2.1 i, zn i]
  have T2nn : ∀ i, 0 ≤ T2 i := fun i => by
    rw [hT2]
    by_cases h : S' i - S i = c
    · rw [hz1 i h]; linarith [hεS i h]
    · rw [hz0 i h]; linarith [hS.1.2.1 i]
  have T1t : T1 ∈ timeFeasibleSet P := by
    refine ⟨T10, T1nn, fun e he => ?_⟩
    rw [hT1, hT1]
    exact K1 e.1 e.2 _ (hS'.1.2.2 e he) (hS.1.2.2 e he)
  have T2t : T2 ∈ timeFeasibleSet P := by
    refine ⟨T20, T2nn, fun e he => ?_⟩
    rw [hT2, hT2]
    exact K2 e.1 e.2 _ (hS''.1.2.2 e he) (hS.1.2.2 e he)
  have G1 : scheduleOrder P S ∩ scheduleOrder P S' ⊆ scheduleOrder P T1 := by
    intro e ⟨h1, h2⟩
    refine ⟨h1.1, ?_⟩
    rw [hT1, hT1]
    have := K1 e.1 e.2 ((P.p e.1 : ℝ)) (by linarith [h2.2]) (by linarith [h1.2])
    linarith
  have G2 : scheduleOrder P S ∩ scheduleOrder P S'' ⊆ scheduleOrder P T2 := by
    intro e ⟨h1, h2⟩
    refine ⟨h1.1, ?_⟩
    rw [hT2, hT2]
    have := K2 e.1 e.2 ((P.p e.1 : ℝ)) (by linarith [h2.2]) (by linarith [h1.2])
    linarith
  have A1 : scheduleOrder P T1 ⊆ scheduleOrder P S := by
    intro e he
    refine ⟨he.1, ?_⟩
    by_contra hcon
    push_neg at hcon
    have h1 := hεord e.1 e.2 hcon
    have h2 := he.2
    rw [hT1, hT1] at h2
    nlinarith [zn e.1, zl e.2]
  have A2 : scheduleOrder P T2 ⊆ scheduleOrder P S := by
    intro e he
    refine ⟨he.1, ?_⟩
    by_contra hcon
    push_neg at hcon
    have h1 := hεord e.1 e.2 hcon
    have h2 := he.2
    rw [hT2, hT2] at h2
    nlinarith [zn e.2, zl e.1]
  have hm1 : z m = 1 := hz1 m rfl
  have N1 : T1 ≠ S := fun h => by
    have := congrFun h m; rw [hT1, hm1] at this; linarith
  have N2 : T2 ≠ S := fun h => by
    have := congrFun h m; rw [hT2, hm1] at this; linarith
  have U1 : IsUniformShift S T1 := ⟨N1, z, hzb, ε, hε.ne', by funext i; simp [hT1]⟩
  have U2 : IsUniformShift S T2 := ⟨N2, z, hzb, -ε, by linarith, by funext i; simp [hT2]⟩
  refine ⟨T1, T2, ⟨T1t, ?_⟩, ⟨T2t, ?_⟩, ?_, ?_, ?_, A1, A2, ?_, ?_⟩
  · rcases hm' with hu | hd
    · exact res_feas P hS.2 T10 T1nn (fun e he => G1 ⟨he, hu he⟩)
    · exact res_feas P hS'.2 T10 T1nn (fun e he => G1 ⟨hd he, he⟩)
  · rcases hm'' with hu | hd
    · exact res_feas P hS.2 T20 T2nn (fun e he => G2 ⟨he, hu he⟩)
    · exact res_feas P hS''.2 T20 T2nn (fun e he => G2 ⟨hd he, he⟩)
  · exact U1
  · exact U2
  · exact ⟨N1, N2, -1, by norm_num, by funext i; simp [hT1, hT2]⟩
  · intro hu e he; exact G1 ⟨he, hu he⟩
  · intro hu e he; exact G2 ⟨he, hu he⟩
lemma opp_uniform (P : Project n K) {S S' S'' : Fin (n+2) → ℝ} (hS : S ∈ feasibleSet P)
    (hS' : S' ∈ feasibleSet P) (hS'' : S'' ∈ feasibleSet P) (hopp : AreOpposite S S' S'')
    (hm' : scheduleOrder P S ⊆ scheduleOrder P S' ∨ scheduleOrder P S' ⊆ scheduleOrder P S)
    (hm'' : scheduleOrder P S ⊆ scheduleOrder P S'' ∨ scheduleOrder P S'' ⊆ scheduleOrder P S) :
    ∃ T1 T2, T1 ∈ feasibleSet P ∧ T2 ∈ feasibleSet P ∧ IsUniformShift S T1 ∧ IsUniformShift S T2 ∧
      AreOpposite S T1 T2 ∧ scheduleOrder P T1 ⊆ scheduleOrder P S ∧
      scheduleOrder P T2 ⊆ scheduleOrder P S ∧
      (scheduleOrder P S ⊆ scheduleOrder P S' → scheduleOrder P S ⊆ scheduleOrder P S'' →
        scheduleOrder P S ⊆ scheduleOrder P T1 ∧ scheduleOrder P S ⊆ scheduleOrder P T2) := by
  obtain ⟨ne1, ne2, lam, hl, he⟩ := hopp
  have hlam : ∀ i, S'' i - S i = lam * (S' i - S i) := fun i => by
    have := congrFun he i; simpa using this
  by_cases hpos : ∃ i, S i < S' i
  · obtain ⟨T1, T2, a, b, c, d, e, f, g, h1, h2⟩ :=
      core P hS hS' hS'' hl hlam hpos hm' hm''
    exact ⟨T1, T2, a, b, c, d, e, f, g, fun u v => ⟨h1 u, h2 v⟩⟩
  · have hneg : ∃ i, S' i < S i := by
      by_contra h
      push_neg at h hpos
      exact ne1 (funext fun i => le_antisymm (hpos i) (h i))
    obtain ⟨i, hi⟩ := hneg
    have hl' : lam⁻¹ < 0 := inv_lt_zero.2 hl
    have hlam' : ∀ i, S' i - S i = lam⁻¹ * (S'' i - S i) := fun i => by
      rw [hlam i, inv_mul_cancel_left₀ hl.ne]
    have hpos' : ∃ i, S i < S'' i := ⟨i, by have := hlam i; nlinarith⟩
    obtain ⟨T1, T2, a, b, c, d, e, f, g, h1, h2⟩ :=
      core P hS hS'' hS' hl' hlam' hpos' hm'' hm'
    obtain ⟨_, _, l2, hl2, he2⟩ := e
    refine ⟨T2, T1, b, a, d, c, ⟨d.1, c.1, l2⁻¹, inv_lt_zero.2 hl2, ?_⟩, g, f, fun u v => ⟨h2 u, h1 v⟩⟩
    funext j
    have := congrFun he2 j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have hne : l2 ≠ 0 := hl2.ne
    field_simp
    linarith

end USH

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.StableSchedules.Project n K)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ ProjSchedTW.StableSchedules.feasibleSet P) :
    ((∃ S', ProjSchedTW.StableSchedules.IsOrderPreservingShift P S S' ∧ ProjSchedTW.ActiveSchedules.IsLeftShift S S') ↔
      (∃ S', ProjSchedTW.StableSchedules.IsOrderPreservingShift P S S' ∧ ProjSchedTW.ActiveSchedules.IsLeftShift S S' ∧ ProjSchedTW.StableSchedules.IsUniformShift S S')) ∧
    ((∃ S', ProjSchedTW.StableSchedules.IsOrderMonotoneShift P S S' ∧ ProjSchedTW.ActiveSchedules.IsLeftShift S S') ↔
      (∃ S', ProjSchedTW.StableSchedules.IsOrderMonotoneShift P S S' ∧ ProjSchedTW.ActiveSchedules.IsLeftShift S S' ∧ ProjSchedTW.StableSchedules.IsUniformShift S S')) ∧
    ((∃ S' S'', ProjSchedTW.StableSchedules.IsOrderPreservingShift P S S' ∧ ProjSchedTW.StableSchedules.IsOrderPreservingShift P S S'' ∧
        ProjSchedTW.StableSchedules.AreOpposite S S' S'') ↔
      (∃ S' S'', ProjSchedTW.StableSchedules.IsOrderPreservingShift P S S' ∧ ProjSchedTW.StableSchedules.IsOrderPreservingShift P S S'' ∧
        ProjSchedTW.StableSchedules.IsUniformShift S S' ∧ ProjSchedTW.StableSchedules.IsUniformShift S S'' ∧ ProjSchedTW.StableSchedules.AreOpposite S S' S'')) ∧
    ((∃ S' S'', ProjSchedTW.StableSchedules.IsOrderMonotoneShift P S S' ∧ ProjSchedTW.StableSchedules.IsOrderMonotoneShift P S S'' ∧
        ProjSchedTW.StableSchedules.AreOpposite S S' S'') ↔
      (∃ S' S'', ProjSchedTW.StableSchedules.IsOrderMonotoneShift P S S' ∧ ProjSchedTW.StableSchedules.IsOrderMonotoneShift P S S'' ∧
        ProjSchedTW.StableSchedules.IsUniformShift S S' ∧ ProjSchedTW.StableSchedules.IsUniformShift S S'' ∧ ProjSchedTW.StableSchedules.AreOpposite S S' S'')) := by
  open ProjSchedTW.StableSchedules in
  refine ⟨⟨?_, fun ⟨S', a, b, _⟩ => ⟨S', a, b⟩⟩, ⟨?_, fun ⟨S', a, b, _⟩ => ⟨S', a, b⟩⟩,
    ⟨?_, fun ⟨S', S'', a, b, _, _, d⟩ => ⟨S', S'', a, b, d⟩⟩,
    ⟨?_, fun ⟨S', S'', a, b, _, _, d⟩ => ⟨S', S'', a, b, d⟩⟩⟩
  · rintro ⟨S', ⟨⟨_, hS', hne⟩, ho⟩, hl⟩
    obtain ⟨S2, hf, hle, hne2, hu, -, hup⟩ := USH.left_uniform P hS hS' hl.1 hl.2 (Or.inl ho)
    exact ⟨S2, ⟨⟨hS, hf, hne2⟩, hup ho⟩, ⟨hle, hne2⟩, hu⟩
  · rintro ⟨S', ⟨⟨_, hS', hne⟩, ho⟩, hl⟩
    obtain ⟨S2, hf, hle, hne2, hu, hm, -⟩ := USH.left_uniform P hS hS' hl.1 hl.2 ho
    exact ⟨S2, ⟨⟨hS, hf, hne2⟩, hm⟩, ⟨hle, hne2⟩, hu⟩
  · rintro ⟨S', S'', ⟨⟨_, hS', hne1⟩, ho1⟩, ⟨⟨_, hS'', hne2⟩, ho2⟩, hopp⟩
    obtain ⟨T1, T2, f1, f2, u1, u2, op, -, -, h⟩ :=
      USH.opp_uniform P hS hS' hS'' hopp (Or.inl ho1) (Or.inl ho2)
    obtain ⟨p1, p2⟩ := h ho1 ho2
    exact ⟨T1, T2, ⟨⟨hS, f1, u1.1⟩, p1⟩, ⟨⟨hS, f2, u2.1⟩, p2⟩, u1, u2, op⟩
  · rintro ⟨S', S'', ⟨⟨_, hS', hne1⟩, ho1⟩, ⟨⟨_, hS'', hne2⟩, ho2⟩, hopp⟩
    obtain ⟨T1, T2, f1, f2, u1, u2, op, a1, a2, -⟩ :=
      USH.opp_uniform P hS hS' hS'' hopp ho1 ho2
    exact ⟨T1, T2, ⟨⟨hS, f1, u1.1⟩, Or.inr a1⟩, ⟨⟨hS, f2, u2.1⟩, Or.inr a2⟩, u1, u2, op⟩
