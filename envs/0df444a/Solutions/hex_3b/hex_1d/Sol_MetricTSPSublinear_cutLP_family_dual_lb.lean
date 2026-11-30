-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_family_dual_lb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:40.351143+00:00
-- url     : https://prove2.me/submissions/11c33144-dd55-4e9f-972f-0ab2d5b30f74

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n m : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (A : Fin m → Finset (Fin n)) (lam : Fin m → ℝ)
    (hA : ∀ i, A i ⊆ S ∧ (A i).Nonempty ∧ A i ≠ S) (hlam : ∀ i, 0 ≤ lam i)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∑ i ∈ Finset.univ.filter (fun i => u ∈ A i ∧ v ∉ A i ∨ v ∈ A i ∧ u ∉ A i), lam i ≤ d u v) :
    ∑ i, lam i ≤ cutLP d S := by
  classical
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hne : ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
      t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e}).Nonempty := by
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun B hB hBne hB' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hBne
    obtain ⟨b, hb, hbB⟩ : ∃ b ∈ S, b ∉ B := by
      by_contra h; push Not at h; exact hB' (Finset.Subset.antisymm hB h)
    have hmem : s(a, b) ∈ cutEdges S B := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbB⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  refine le_csInf hne ?_
  rintro t ⟨x, hx, rfl⟩
  -- "the pair e is separated by A i"
  let sep : Fin m → Sym2 (Fin n) → Prop := fun i e => e ∈ cutEdges S (A i)
  have hcutsub : ∀ i, cutEdges S (A i) ⊆ pairsIn S := by
    intro i e he
    unfold cutEdges at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_sdiff] at hab
    simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
    exact ⟨⟨(hA i).1 hab.1, hab.2.1⟩, fun h => hab.2.2 (h ▸ hab.1)⟩
  have h1 : ∀ i, lam i ≤ ∑ e ∈ pairsIn S, (if sep i e then lam i * x e else 0) := by
    intro i
    have hc := hx.2 (A i) (hA i).1 (hA i).2.1 (hA i).2.2
    rw [← Finset.sum_filter]
    have hfil : (pairsIn S).filter (fun e => sep i e) = cutEdges S (A i) := by
      ext e; simp only [Finset.mem_filter, sep]
      exact ⟨fun h => h.2, fun h => ⟨hcutsub i h, h⟩⟩
    rw [hfil, ← Finset.mul_sum]
    calc lam i = lam i * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (hlam i)
  have h2 : ∑ i, lam i ≤ ∑ e ∈ pairsIn S, ∑ i, (if sep i e then lam i * x e else 0) := by
    rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun i _ => h1 i)
  have h3 : ∀ e ∈ pairsIn S, ∑ i, (if sep i e then lam i * x e else 0) ≤
      DoublingMST.edgeCost d e * x e := by
    intro e he
    induction e with
    | _ a b =>
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      obtain ⟨⟨ha, hb⟩, hab⟩ := he
      have hsepiff : ∀ i, sep i s(a, b) ↔ (a ∈ A i ∧ b ∉ A i ∨ b ∈ A i ∧ a ∉ A i) := by
        intro i
        simp only [sep, cutEdges, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Prod.exists]
        constructor
        · rintro ⟨p, q, ⟨hp, hqS, hq⟩, hpq⟩
          rw [Sym2.eq_iff] at hpq
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hp, hq⟩
          · exact Or.inr ⟨hp, hq⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨a, b, ⟨h1, hb, h2⟩, rfl⟩
          · exact ⟨b, a, ⟨h1, ha, h2⟩, Sym2.eq_swap⟩
      have : ∑ i, (if sep i s(a, b) then lam i * x s(a, b) else 0) =
          (∑ i ∈ Finset.univ.filter (fun i => a ∈ A i ∧ b ∉ A i ∨ b ∈ A i ∧ a ∉ A i), lam i) *
            x s(a, b) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases h : sep i s(a, b)
        · rw [if_pos h, if_pos ((hsepiff i).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((hsepiff i).mpr h'))]
      rw [this, hcmk]
      exact mul_le_mul_of_nonneg_right (hsep a ha b hb hab) (hx.1 _)
  linarith [Finset.sum_le_sum h3]
