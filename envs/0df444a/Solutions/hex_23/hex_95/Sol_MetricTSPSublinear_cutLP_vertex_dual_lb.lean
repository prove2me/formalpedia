-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_vertex_dual_lb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:17:17.48614+00:00
-- url     : https://prove2.me/submissions/98334784-e260-4d95-b7a6-8938cc9c737b

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) (y : Fin n → ℝ) (hy0 : ∀ v ∈ S, 0 ≤ y v)
    (hyd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → y u + y v ≤ d u v) :
    ∑ v ∈ S, y v ≤ cutLP d S := by
  classical
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hne : ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
      t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e}).Nonempty := by
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ S, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges S A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  refine le_csInf hne ?_
  rintro t ⟨x, hx, rfl⟩
  have h1 : ∀ v ∈ S, y v ≤ ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), y v * x e := by
    intro v hv
    have hsub : ({v} : Finset (Fin n)) ⊆ S := Finset.singleton_subset_iff.mpr hv
    have hneS : ({v} : Finset (Fin n)) ≠ S := by
      intro h; rw [← h] at hS; simp at hS
    have hcut := hx.2 {v} hsub (Finset.singleton_nonempty v) hneS
    have hcsub : cutEdges S {v} ⊆ (pairsIn S).filter (fun e => v ∈ e) := by
      intro e he
      unfold cutEdges at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff] at hab
      obtain ⟨rfl, hbS, hbv⟩ := hab
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
        Sym2.mem_iff]
      exact ⟨⟨⟨hv, hbS⟩, fun h => hbv (h ▸ rfl)⟩, by simp⟩
    calc y v = y v * 1 := (mul_one _).symm
      _ ≤ y v * ∑ e ∈ cutEdges S {v}, x e := mul_le_mul_of_nonneg_left hcut (hy0 v hv)
      _ = ∑ e ∈ cutEdges S {v}, y v * x e := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcsub
          (fun e _ _ => mul_nonneg (hy0 v hv) (hx.1 e))
  have h2 : ∑ v ∈ S, y v ≤ ∑ v ∈ S, ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), y v * x e :=
    Finset.sum_le_sum h1
  have h3 : ∑ v ∈ S, ∑ e ∈ (pairsIn S).filter (fun e => v ∈ e), y v * x e =
      ∑ e ∈ pairsIn S, ∑ v ∈ S, (if v ∈ e then y v * x e else 0) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  have h4 : ∀ e ∈ pairsIn S, ∑ v ∈ S, (if v ∈ e then y v * x e else 0) ≤
      DoublingMST.edgeCost d e * x e := by
    intro e he
    induction e with
    | _ a b =>
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      obtain ⟨⟨ha, hb⟩, hab⟩ := he
      rw [← Finset.sum_filter]
      have hf : S.filter (fun v => v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨ha, Or.inl rfl⟩
          · exact ⟨hb, Or.inr rfl⟩
      rw [hf, Finset.sum_pair hab, ← add_mul, hcmk]
      exact mul_le_mul_of_nonneg_right (hyd a ha b hb hab) (hx.1 _)
  linarith [Finset.sum_le_sum h4]
