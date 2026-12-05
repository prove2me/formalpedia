-- Prove2me | solution 1 for EqualSubsetSum.Faster.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:14:21.288557+00:00
-- url     : https://prove2.me/submissions/dadcd0f5-5b4a-4dc8-8905-3df3ae90d2fa

import Mathlib
import Definitions.hex_b0.hex_5c.Def_EqualSubsetSum_Faster_Problem
import Definitions.hex_61.hex_b7.Def_EqualSubsetSum_Faster_Cube

open EqualSubsetSum.Faster Finset

private theorem cubeDist {n s : ℕ} {y : Fin n → ℤ} {C : Fin n → Finset ℤ}
    (hs : ∀ d, IsSolution y d → s ≤ (supp d).card) (hc : IsTranslatedCube C)
    {u w : Fin n → ℤ} (hu : u ∈ cubeMembers C) (hw : w ∈ cubeMembers C)
    (hne : u ≠ w) (he : weightedSum u y = weightedSum w y) :
    s ≤ ∑ i, (if u i ≠ w i then 1 else 0 : ℕ) := by
  classical
  obtain ⟨z, hz, hc⟩ := hc
  let d := fun i => (u i - w i) / z
  have coord (i : Fin n) : (d i = -1 ∨ d i = 0 ∨ d i = 1) ∧ z * d i = u i - w i := by
    have h := Fintype.mem_piFinset.mp hu i
    have k := Fintype.mem_piFinset.mp hw i
    rcases hc i with h1 | ⟨c, h2⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      rw [ha] at h k
      simp only [mem_singleton] at h k
      simp [d, h, k]
    · rw [h2] at h k
      simp only [mem_insert, mem_singleton] at h k
      rcases hz with rfl | rfl <;> rcases h with h | h <;> rcases k with k | k <;>
        simp [d, h, k] <;> omega
  have zne : z ≠ 0 := by omega
  have hd : IsSolution y d := by
    refine ⟨?_, fun i => (coord i).1, ?_⟩
    · intro h
      apply hne
      funext i
      have hi := (coord i).2
      rw [h] at hi
      simpa using (sub_eq_zero.mp (show u i - w i = 0 by simpa using hi.symm))
    · refine (mul_eq_zero.mp (show z * weightedSum d y = 0 from ?_)).resolve_left zne
      unfold weightedSum at he ⊢
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc, (coord _).2, sub_mul]
      rw [Finset.sum_sub_distrib, he, sub_self]
  have dist (i : Fin n) : d i ≠ 0 ↔ u i ≠ w i := by
    have hi := (coord i).2
    constructor
    · intro h heq
      rw [heq, sub_self] at hi
      exact h ((mul_eq_zero.mp hi).resolve_left zne)
    · intro h hzero
      rw [hzero, mul_zero] at hi
      exact h (sub_eq_zero.mp hi.symm)
  simpa only [supp, Finset.card_filter, dist] using hs d hd

private theorem cubeColumn {n : ℕ} {C : Fin n → Finset ℤ} (hc : IsTranslatedCube C)
    (S : Finset (Fin n → ℤ)) (hS : S ⊆ cubeMembers C) (i : Fin n) :
    (∑ u ∈ S, ∑ w ∈ S, (if u i ≠ w i then 1 else 0 : ℕ)) ≤
      if (C i).card = 2 then 2 * (S.card ^ 2 / 4) else 0 := by
  classical
  obtain ⟨z, hz, h⟩ := hc
  have memC (u) (hu : u ∈ S) : u i ∈ C i := Fintype.mem_piFinset.mp (hS hu) i
  rcases h i with h1 | ⟨a, ha⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have allEq (u) (hu : u ∈ S) : u i = a := by simpa [ha] using memC u hu
    rw [if_neg (by omega)]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro w hw
    simp [allEq u hu, allEq w hw]
  · have haz : a ≠ a + z := by omega
    have hc2 : (C i).card = 2 := by simp [ha, haz]
    rw [if_pos hc2]
    have vals (u) (hu : u ∈ S) : u i = a ∨ u i = a + z := by simpa [ha] using memC u hu
    let k := (S.filter fun u => u i = a).card
    let l := (S.filter fun u => u i ≠ a).card
    have hkl : k + l = S.card := Finset.card_filter_add_card_filter_not (s := S) _
    have row (u) (hu : u ∈ S) : (∑ w ∈ S, (if u i ≠ w i then 1 else 0 : ℕ)) =
        if u i = a then l else k := by
      by_cases h : u i = a
      · simp only [if_pos h]
        dsimp only [l]
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro w _
        simp [h, ne_comm]
      · rw [if_neg h]
        dsimp only [k]
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro w hw
        have hh := (vals u hu).resolve_left h
        rcases vals w hw with h' | h' <;> simp [hh, h', haz, Ne.symm haz]
    have total : (∑ u ∈ S, (if u i = a then l else k)) = 2 * (k * l) := by
      rw [Finset.sum_ite]
      simp only [sum_const, nsmul_eq_mul]
      change k * l + l * k = _
      ring
    have bound : 4 * (k * l) ≤ (k + l)^2 := by
      have hi : 4 * ((k : ℤ) * l) ≤ ((k : ℤ) + l)^2 := by nlinarith [sq_nonneg ((k : ℤ) - l)]
      exact_mod_cast hi
    rw [hkl] at bound
    rw [Finset.sum_congr rfl row, total]
    omega

private theorem cubeCount {n s : ℕ} {y : Fin n → ℤ} {C : Fin n → Finset ℤ}
    (hs : ∀ d, IsSolution y d → s ≤ (supp d).card) (hc : IsTranslatedCube C)
    (S : Finset (Fin n → ℤ)) (hS : S ⊆ cubeMembers C)
    (he : ∀ u ∈ S, ∀ w ∈ S, weightedSum u y = weightedSum w y) :
    S.card.choose 2 * s ≤ freeCoords C * (S.card ^ 2 / 4) := by
  classical
  let D := fun (u w : Fin n → ℤ) (i : Fin n) => (if u i ≠ w i then 1 else 0 : ℕ)
  have row (u) (hu : u ∈ S) : (S.card - 1) * s ≤ ∑ w ∈ S, ∑ i, D u w i := by
    calc
      _ = ∑ _w ∈ S.erase u, s := by simp [Finset.card_erase_of_mem hu]
      _ ≤ ∑ w ∈ S.erase u, ∑ i, D u w i := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
        exact cubeDist hs hc (hS hu) (hS hw) hne.symm (he u hu w hw)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; omega)
  have hcount : S.card * ((S.card - 1) * s) ≤ freeCoords C * (2 * (S.card ^ 2 / 4)) := calc
    _ = ∑ _u ∈ S, (S.card - 1) * s := by simp
    _ ≤ ∑ u ∈ S, ∑ w ∈ S, ∑ i, D u w i := Finset.sum_le_sum row
    _ = ∑ i, ∑ u ∈ S, ∑ w ∈ S, D u w i := by
      calc
        _ = ∑ u ∈ S, ∑ i, ∑ w ∈ S, D u w i := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    _ ≤ ∑ i, (if (C i).card = 2 then 2 * (S.card ^ 2 / 4) else 0) :=
      Finset.sum_le_sum fun i _ => cubeColumn hc S hS i
    _ = _ := by simp [Finset.sum_ite, freeCoords]
  have hchoose : S.card.choose 2 * 2 = S.card * (S.card - 1) := by
    simpa using Nat.choose_succ_right_eq S.card 1
  rw [← Nat.mul_assoc, ← hchoose] at hcount
  nlinarith only [hcount]

theorem solution {n : ℕ} (y : Fin n → ℤ) (s : ℕ)
    (hs : ∀ d, IsSolution y d → s ≤ (supp d).card)
    (C : Fin n → Finset ℤ) (hC : IsTranslatedCube C) :
    (∀ S ⊆ cubeMembers C, 2 ≤ S.card →
        (∀ u ∈ S, ∀ u' ∈ S, weightedSum u y = weightedSum u' y) →
        S.card.choose 2 * s ≤ freeCoords C * (S.card ^ 2 / 4)) ∧
    (freeCoords C < s → ∀ u ∈ cubeMembers C, ∀ u' ∈ cubeMembers C,
        weightedSum u y = weightedSum u' y → u = u') ∧
    (2 * freeCoords C < 3 * s → ∀ S ⊆ cubeMembers C,
        (∀ u ∈ S, ∀ u' ∈ S, weightedSum u y = weightedSum u' y) → S.card ≤ 2) ∧
    (freeCoords C < 2 * s → ∀ S ⊆ cubeMembers C,
        (∀ u ∈ S, ∀ u' ∈ S, weightedSum u y = weightedSum u' y) →
        (S.card : ℝ) ≤ 2 * s / (2 * s - freeCoords C)) := by
  classical
  refine ⟨fun S hS _ he => cubeCount hs hC S hS he, ?_, ?_, ?_⟩
  · intro hv u hu w hw he
    by_contra hne
    let T : Finset (Fin n → ℤ) := {u, w}
    have ht : T.card = 2 := by simp [T, hne]
    have hsub : T ⊆ cubeMembers C := by
      intro a ha
      simp only [T, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hu
      · exact hw
    have same (a) (ha : a ∈ T) : weightedSum a y = weightedSum w y := by
      simp only [T, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [he]
    have h := cubeCount hs hC T hsub (fun a ha b hb => (same a ha).trans (same b hb).symm)
    rw [ht] at h
    norm_num [Nat.choose] at h
    omega
  · intro hv S hS he
    by_contra! h
    obtain ⟨T, hTS, ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    have hb := cubeCount hs hC T (hTS.trans hS) (fun a ha b hb => he a (hTS ha) b (hTS hb))
    rw [ht] at hb
    norm_num [Nat.choose] at hb
    omega
  · intro hv S hS he
    have hp : (freeCoords C : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hv
    apply (le_div_iff₀ (sub_pos.mpr hp)).2
    by_cases hzero : S.card = 0
    · simp [hzero]
    have hm : 1 ≤ S.card := by omega
    have hb := cubeCount hs hC S hS he
    have hc : S.card.choose 2 * 2 = S.card * (S.card - 1) := by
      simpa using Nat.choose_succ_right_eq S.card 1
    have poly : 2 * (S.card * (S.card - 1)) * s ≤ freeCoords C * S.card ^ 2 := calc
      _ = (S.card.choose 2 * s) * 4 := by rw [← hc]; ring
      _ ≤ (freeCoords C * (S.card ^ 2 / 4)) * 4 := Nat.mul_le_mul_right 4 hb
      _ = freeCoords C * (S.card ^ 2 / 4 * 4) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have hr : (2 : ℝ) * (S.card * ((S.card - 1 : ℕ) : ℝ)) * s ≤ freeCoords C * (S.card : ℝ)^2 := by
      exact_mod_cast poly
    rw [Nat.cast_sub hm, Nat.cast_one] at hr
    have hmpos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    apply (mul_le_mul_iff_right₀ hmpos).mp
    nlinarith only [hr]
