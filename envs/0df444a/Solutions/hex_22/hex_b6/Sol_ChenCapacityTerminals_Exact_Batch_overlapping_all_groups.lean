-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_all_groups
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:28:04.17347+00:00
-- url     : https://prove2.me/submissions/0adec9e8-34e9-4919-a56d-ad0487d679d0

import Theorems.hex_f1.hex_d1.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_objective
import Theorems.hex_79.hex_db.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_network
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma fa_cut_empty (G : Network) : cut G ∅ = 0 := by
  unfold cut weight; simp

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- for every group J of terminals, the Lemma 3.1 oracle call at U = 5 returns {x} ∪ J,
    -- and nothing for the empty group
    ∀ J ⊆ ({1, 2, 3, 4} : Finset ℕ),
      (O ⟨enclosureNetwork G J 5 z, 0, z⟩).shore.erase z = if J = ∅ then ∅ else insert 5 J := by
  intro cap G J hJ
  obtain ⟨hV, -, -, -⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_network
  obtain ⟨hcut0, -, hobjJ⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_objective
  have hGv : G.vertices = {0, 1, 2, 3, 4, 5} := by
    show (univ : Finset (Fin 6)).image Fin.val = _
    decide
  have hzG : z ∉ G.vertices := by
    rw [hGv]; simp only [mem_insert, mem_singleton]; omega
  have hJV : J ⊆ G.vertices \ {0} :=
    hJ.trans (by rw [hGv]; decide)
  have h0 : (0 : ℕ) ∈ G.vertices := by rw [hGv]; decide
  obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO G hV 0
    h0 J hJV 5 (by norm_num) z hzG (fun _ => 0)
  set B := (O ⟨enclosureNetwork G J 5 z, 0, z⟩).shore.erase z with hBdef
  have hBV : B ⊆ G.vertices \ {0} := hEnc.1
  have hmin : ∀ X ⊆ G.vertices \ {0},
      cut G B - 5 * ((J ∩ B).card : ℝ) ≤ cut G X - 5 * ((J ∩ X).card : ℝ) := by
    intro X hX
    have := hEnc.2 X hX
    unfold enclosureObjective at this
    exact this
  have hroot : ∀ X ⊆ G.vertices \ {0}, X.Nonempty → RootSide G 0 X := fun X hX hne =>
    ⟨fun v hv => (mem_sdiff.1 (hX hv)).1, hne, fun h => (mem_sdiff.1 (hX h)).2 (mem_singleton_self 0)⟩
  have hJ5 : (5 : ℕ) ∉ J := fun h => by have := hJ h; simp at this
  have hle0 := hmin ∅ (empty_subset _)
  simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, fa_cut_empty] at hle0
  split_ifs with hJe
  · -- empty group: the region is empty
    subst hJe
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hB : RootSide G 0 B := hroot B hBV ⟨v, hv⟩
    by_cases h5 : 5 ∈ B
    · have : cut G B - 5 * ((∅ ∩ B).card : ℝ) =
          1 + (((B.erase 5) \ ∅).card : ℝ) - 4 * ((∅ ∩ B).card : ℝ) :=
        (hobjJ ∅ (empty_subset _) B hB).2 h5
      simp only [empty_inter, card_empty, Nat.cast_zero, mul_zero, sub_zero, sdiff_empty] at this hle0
      have hpos : (0 : ℝ) ≤ ((B.erase 5).card : ℝ) := Nat.cast_nonneg _
      linarith
    · have : cut G B = 11 * B.card := hcut0 B hB h5
      simp only [empty_inter, card_empty, Nat.cast_zero, mul_zero, sub_zero] at hle0
      have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.2.1.card_pos
      linarith
  · -- nonempty group: the region is {x} ∪ J
    have hJne : J.Nonempty := nonempty_iff_ne_empty.2 hJe
    have hY : insert 5 J ⊆ G.vertices \ {0} := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · rw [hGv]; decide
      · exact hJV hv
    have hYroot := hroot _ hY (insert_nonempty _ _)
    have hYobj : cut G (insert 5 J) - 5 * ((J ∩ insert 5 J).card : ℝ) =
        1 + ((((insert 5 J).erase 5) \ J).card : ℝ) - 4 * ((J ∩ insert 5 J).card : ℝ) :=
      (hobjJ J hJ _ hYroot).2 (mem_insert_self _ _)
    rw [erase_insert hJ5, show J \ J = ∅ by simp, card_empty,
      show J ∩ insert 5 J = J from inter_eq_left.2 (subset_insert _ _)] at hYobj
    have hBle := hmin _ hY
    rw [show J ∩ insert 5 J = J from inter_eq_left.2 (subset_insert _ _), hYobj] at hBle
    simp only [Nat.cast_zero, add_zero] at hBle
    have hJc : (1 : ℝ) ≤ J.card := by exact_mod_cast hJne.card_pos
    have hBne : B.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [he] at hBle
      simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, fa_cut_empty] at hBle
      linarith
    have hB : RootSide G 0 B := hroot B hBV hBne
    have h5 : 5 ∈ B := by
      by_contra h5
      have : 0 ≤ cut G B - 5 * ((J ∩ B).card : ℝ) := (hobjJ J hJ B hB).1 h5
      linarith
    have hBobj : cut G B - 5 * ((J ∩ B).card : ℝ) =
        1 + (((B.erase 5) \ J).card : ℝ) - 4 * ((J ∩ B).card : ℝ) := (hobjJ J hJ B hB).2 h5
    rw [hBobj] at hBle
    have hcap : (J ∩ B).card ≤ J.card := card_le_card inter_subset_left
    have hcap' : ((J ∩ B).card : ℝ) ≤ J.card := by exact_mod_cast hcap
    have hd0 : (((B.erase 5) \ J).card : ℝ) = 0 := by
      have : (0 : ℝ) ≤ (((B.erase 5) \ J).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hJB : ((J ∩ B).card : ℝ) = J.card := by
      have : (0 : ℝ) ≤ (((B.erase 5) \ J).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hsd : (B.erase 5) \ J = ∅ := by
      rw [← card_eq_zero]; exact_mod_cast hd0
    have hJsub : J ⊆ B := by
      have h1 : J ∩ B = J := eq_of_subset_of_card_le inter_subset_left (by exact_mod_cast hJB.ge)
      rw [← h1]; exact inter_subset_right
    ext n
    constructor
    · intro hn
      by_cases hn5 : n = 5
      · rw [hn5]; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        by_contra hnJ
        have : n ∈ (B.erase 5) \ J := mem_sdiff.2 ⟨mem_erase.2 ⟨hn5, hn⟩, hnJ⟩
        rw [hsd] at this
        exact absurd this (notMem_empty n)
    · intro hn
      rcases mem_insert.1 hn with rfl | hn
      · exact h5
      · exact hJsub hn
