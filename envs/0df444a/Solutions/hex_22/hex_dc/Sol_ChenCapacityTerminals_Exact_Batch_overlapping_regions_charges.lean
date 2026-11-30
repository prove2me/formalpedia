-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_regions_charges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:11:59.002027+00:00
-- url     : https://prove2.me/submissions/c4b47a8c-1f00-4bdf-b2d3-ba5487b023dd

import Theorems.hex_1e.hex_e4.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_oracle

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma oc_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma oc_bridge {n : ℕ} (cap : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    cut ⟨(univ : Finset (Fin n)).image Fin.val, (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩ (X.image Fin.val) =
      ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
  unfold cut weight
  rw [oc_list_sum]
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

set_option maxRecDepth 100000 in
lemma oc_abstract :
    let cap : Fin 6 → Fin 6 → ℤ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    ∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
      (X.card : ℤ) ≤ X.sum fun v => (Finset.univ \ X).sum fun u => cap u v := by
  decide

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- the two regions computed by Lemma 3.1 with U = 5
    let B₁ : Finset ℕ := (O ⟨enclosureNetwork G {1, 2} 5 z, 0, z⟩).shore.erase z
    let B₂ : Finset ℕ := (O ⟨enclosureNetwork G {3, 4} 5 z, 0, z⟩).shore.erase z
    -- with unit masses the graph is conditioned at rate η = 1 ...
    Conditioned G 0 (fun _ => 1) 1 ∧
    -- ... each region's mass is charged to its own terminals: b(B) ≤ (U/η) |J ∩ B| ...
    (mass (fun _ => 1) B₁ : ℝ) ≤ 5 / 1 * ((({1, 2} : Finset ℕ) ∩ B₁).card : ℝ) ∧
    (mass (fun _ => 1) B₂ : ℝ) ≤ 5 / 1 * ((({3, 4} : Finset ℕ) ∩ B₂).card : ℝ) ∧
    -- ... and the charges genuinely overlap: the regions share x, so their total mass 6
    -- exceeds the 5 nonroot vertices
    5 ∈ B₁ ∩ B₂ ∧ mass (fun _ => 1) B₁ + mass (fun _ => 1) B₂ = 6 ∧
    (G.vertices \ {0}).card = 5 := by
  intro cap G B₁ B₂
  obtain ⟨h1, h2, -, -⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_oracle O hO z hz
  have hB1 : B₁ = {5, 1, 2} := h1
  have hB2 : B₂ = {5, 3, 4} := h2
  have hbr := oc_bridge cap
  have hab := oc_abstract
  dsimp only at hab
  have hcast : ∀ X : Finset (Fin 6),
      (Int.cast (X.sum fun v => (univ \ X).sum fun u =>
        (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) : ℝ) =
        ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
    intro X; push_cast; rfl
  have hV6 : G.vertices = {0, 1, 2, 3, 4, 5} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    have hYV : Y ⊆ G.vertices := fun y hy => (mem_sdiff.1 (hY hy)).1
    have hY0 : (0 : ℕ) ∉ Y := fun h => by have := hY h; simp at this
    set X' := univ.filter fun v : Fin 6 => v.val ∈ Y
    have hYe : Y = X'.image Fin.val := by
      ext n
      simp only [X', mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hn
        obtain ⟨v, -, hv⟩ := mem_image.1 (hYV hn)
        exact ⟨v, hv ▸ hn, hv⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    have hX'0 : (0 : Fin 6) ∉ X' := by simpa [X'] using hY0
    have hmass : (mass (fun _ => 1) Y : ℝ) = (X'.card : ℝ) := by
      unfold mass; rw [hYe, sum_const, card_image_of_injective _ Fin.val_injective]; simp
    rw [hmass, one_mul, hYe, hbr, ← hcast]
    exact_mod_cast hab X' hX'0
  · rw [hB1, show (({1, 2} : Finset ℕ) ∩ {5, 1, 2}) = {1, 2} by decide]
    unfold mass; norm_num
  · rw [hB2, show (({3, 4} : Finset ℕ) ∩ {5, 3, 4}) = {3, 4} by decide]
    unfold mass; norm_num
  · rw [hB1, hB2]; decide
  · rw [hB1, hB2]; unfold mass; decide
  · rw [hV6]; decide
