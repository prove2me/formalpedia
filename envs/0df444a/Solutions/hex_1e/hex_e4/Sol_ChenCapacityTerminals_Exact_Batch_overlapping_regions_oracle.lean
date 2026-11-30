-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_regions_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:57.711023+00:00
-- url     : https://prove2.me/submissions/d8beee45-3db2-449c-9eca-ad24ea9a176f

import Theorems.hex_79.hex_db.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_network
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma ro_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma ro_bridge {n : ℕ} (cap : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    cut ⟨(univ : Finset (Fin n)).image Fin.val, (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩ (X.image Fin.val) =
      ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
  unfold cut weight
  rw [ro_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  have hmem : ∀ u : Fin n, u.val ∈ X.image Fin.val ↔ u ∈ X := fun u => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => (Fin.ext hwe) ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  have hin : ∀ u : Fin n, u.val ∈ (univ : Finset (Fin n)).image Fin.val \ X.image Fin.val ↔ u ∉ X :=
    fun u => by
      rw [mem_sdiff, hmem]
      exact ⟨fun h => h.2, fun h => ⟨mem_image_of_mem _ (mem_univ u), h⟩⟩
  simp only [Finset.sum_map_toList, hin, hmem]
  rw [Finset.sum_comm]
  have hy : ∀ y, (∑ x, if x ∉ X ∧ y ∈ X then cap x y else 0) =
      if y ∈ X then ∑ x ∈ univ \ X, cap x y else 0 := by
    intro y
    split_ifs with hyX
    · rw [← Finset.sum_filter]; congr 1; ext x; simp [hyX]
    · simp [hyX]
  simp_rw [hy]
  rw [← Finset.sum_filter]; congr 1; ext x; simp

lemma ro_cut_empty (G : Network) : cut G ∅ = 0 := by
  unfold cut weight; simp

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- Lemma 3.1 with U = 5: the single oracle call for J₁ = {1,2} returns the region {x,1,2} ...
    (O ⟨enclosureNetwork G {1, 2} 5 z, 0, z⟩).shore.erase z = {5, 1, 2} ∧
    -- ... the call for J₂ = {3,4} returns the region {x,3,4} ...
    (O ⟨enclosureNetwork G {3, 4} 5 z, 0, z⟩).shore.erase z = {5, 3, 4} ∧
    -- ... and each terminal has a minimum q-to-t sink side inside its own region
    (∀ t ∈ ({1, 2} : Finset ℕ), ∃ X, OptimalPair G 0 t X ∧ X ⊆ {5, 1, 2}) ∧
    (∀ t ∈ ({3, 4} : Finset ℕ), ∃ X, OptimalPair G 0 t X ∧ X ⊆ {5, 3, 4}) := by
  intro cap G
  obtain ⟨hV, hJ1, hJ2, -⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_network
  have h0 : (0 : ℕ) ∈ G.vertices := mem_image.2 ⟨0, mem_univ _, rfl⟩
  have hzV : z ∉ G.vertices := by
    intro h
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    have := v.isLt; omega
  have hsub : ∀ (J : Finset ℕ), J ⊆ ({1, 2, 3, 4} : Finset ℕ) → J ⊆ G.vertices \ {0} := by
    intro J hJ t ht
    have := hJ ht
    simp only [mem_insert, mem_singleton] at this
    rw [mem_sdiff, mem_singleton]
    refine ⟨mem_image.2 ⟨⟨t, by omega⟩, mem_univ _, rfl⟩, by omega⟩
  have hbr := ro_bridge cap
  have hc512 : cut G {5, 1, 2} = 3 := by
    have : ({5, 1, 2} : Finset ℕ) = ({5, 1, 2} : Finset (Fin 6)).image Fin.val := by decide
    rw [this, hbr, show (univ \ ({5, 1, 2} : Finset (Fin 6))) = {0, 3, 4} by decide]
    simp only [Finset.sum_insert (show (5:Fin 6) ∉ ({1, 2} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (1:Fin 6) ∉ ({2} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (0:Fin 6) ∉ ({3, 4} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (3:Fin 6) ∉ ({4} : Finset (Fin 6)) by decide), Finset.sum_singleton]
    simp only [cap]
    simp (config := {decide := true})
    norm_num
  have hc534 : cut G {5, 3, 4} = 3 := by
    have : ({5, 3, 4} : Finset ℕ) = ({5, 3, 4} : Finset (Fin 6)).image Fin.val := by decide
    rw [this, hbr, show (univ \ ({5, 3, 4} : Finset (Fin 6))) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert (show (5:Fin 6) ∉ ({3, 4} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (3:Fin 6) ∉ ({4} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (0:Fin 6) ∉ ({1, 2} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (1:Fin 6) ∉ ({2} : Finset (Fin 6)) by decide), Finset.sum_singleton]
    simp only [cap]
    simp (config := {decide := true})
    norm_num
  -- the enclosure returned by the oracle is the unique minimizing region
  have region : ∀ (J R : Finset ℕ), J ⊆ ({1, 2, 3, 4} : Finset ℕ) → R ⊆ G.vertices \ {0} →
      cut G R - 5 * ((J ∩ R).card : ℝ) < 0 →
      (∀ X, RootSide G 0 X →
        cut G R - 5 * ((J ∩ R).card : ℝ) ≤ cut G X - 5 * ((J ∩ X).card : ℝ) ∧
        (cut G X - 5 * ((J ∩ X).card : ℝ) = cut G R - 5 * ((J ∩ R).card : ℝ) → X = R)) →
      (O ⟨enclosureNetwork G J 5 z, 0, z⟩).shore.erase z = R ∧
        ∀ t ∈ J, t ∈ R → ∃ X, OptimalPair G 0 t X ∧ X ⊆ R := by
    intro J R hJ hR hneg huniq
    obtain ⟨-, hEnc, -, hin, -, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO G hV 0 h0
      J (hsub J hJ) 5 (by norm_num) z hzV (fun _ => 0)
    set B := (O ⟨enclosureNetwork G J 5 z, 0, z⟩).shore.erase z with hBdef
    have hle := hEnc.2 R hR
    unfold enclosureObjective at hle
    have hBne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hB
      have h0' := hEnc.2 ∅ (empty_subset _)
      unfold enclosureObjective at h0'
      rw [hB] at hle
      simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, ro_cut_empty] at hle
      linarith
    have hBroot : RootSide G 0 B := by
      refine ⟨fun x hx => (mem_sdiff.1 (hEnc.1 hx)).1, hBne, fun h => ?_⟩
      have := hEnc.1 h
      simp at this
    obtain ⟨hge, heq⟩ := huniq B hBroot
    have hBR : B = R := heq (le_antisymm hle hge)
    refine ⟨hBR, fun t ht htR => ?_⟩
    exact hin t (mem_inter.2 ⟨ht, hBR ▸ htR⟩) |>.imp fun X hX => ⟨hX.1, hBR ▸ hX.2⟩
  have hR512 : ({5, 1, 2} : Finset ℕ) ⊆ G.vertices \ {0} := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rw [mem_sdiff, mem_singleton]; exact ⟨mem_image.2 ⟨⟨t, by omega⟩, mem_univ _, rfl⟩, by omega⟩
  have hR534 : ({5, 3, 4} : Finset ℕ) ⊆ G.vertices \ {0} := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rw [mem_sdiff, mem_singleton]; exact ⟨mem_image.2 ⟨⟨t, by omega⟩, mem_univ _, rfl⟩, by omega⟩
  have hn1 : cut G {5, 1, 2} - 5 * (((({1, 2} : Finset ℕ) ∩ {5, 1, 2})).card : ℝ) < 0 := by
    rw [hc512, show (({1, 2} : Finset ℕ) ∩ {5, 1, 2}) = {1, 2} by decide]; norm_num
  have hn2 : cut G {5, 3, 4} - 5 * (((({3, 4} : Finset ℕ) ∩ {5, 3, 4})).card : ℝ) < 0 := by
    rw [hc534, show (({3, 4} : Finset ℕ) ∩ {5, 3, 4}) = {3, 4} by decide]; norm_num
  obtain ⟨r1, p1⟩ := region {1, 2} {5, 1, 2} (by decide) hR512 hn1 hJ1
  obtain ⟨r2, p2⟩ := region {3, 4} {5, 3, 4} (by decide) hR534 hn2 hJ2
  refine ⟨r1, r2, fun t ht => p1 t ht ?_, fun t ht => p2 t ht ?_⟩
  · simp only [mem_insert, mem_singleton] at ht ⊢; omega
  · simp only [mem_insert, mem_singleton] at ht ⊢; omega
