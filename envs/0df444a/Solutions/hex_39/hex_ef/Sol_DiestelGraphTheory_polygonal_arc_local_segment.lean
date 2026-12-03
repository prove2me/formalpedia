-- Prove2me | solution 1 for DiestelGraphTheory.polygonal_arc_local_segment
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:24:18.410793+00:00
-- url     : https://prove2.me/submissions/7d9f0a4a-9b59-4eec-a5e3-91dc89933a8c

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc

open Set DiestelGraphTheory

theorem solution {A : Set (ℝ × ℝ)} {o y : ℝ × ℝ} (hA : IsArcBetween A o y) :
    ∃ b : ℝ × ℝ, b ≠ o ∧ segment ℝ o b ⊆ A ∧
      ∃ r : ℝ, 0 < r ∧ A ∩ Metric.ball o r = segment ℝ o b ∩ Metric.ball o r := by
  classical
  obtain ⟨⟨n, S, hS, hUnion⟩, f, hf, hfRange, h0, _⟩ := hA
  have ho : o ∈ A := hfRange ▸ ⟨0, h0⟩
  rw [hUnion] at ho
  obtain ⟨i, hoi⟩ := mem_iUnion.mp ho
  have hSi : S i ⊆ A := hUnion.symm ▸ subset_iUnion S i
  obtain ⟨p, q, hpq, hEq⟩ := hS i
  have hSeg : S i = segment ℝ p q := by
    rw [hEq, segment_eq_image']
    ext z
    exact ⟨fun ⟨t, ht₀, ht₁, ht⟩ => ⟨t, ⟨ht₀, ht₁⟩, ht.symm⟩,
      fun ⟨t, ht, he⟩ => ⟨t, ht.1, ht.2, he.symm⟩⟩
  rw [hSeg] at hoi hSi
  have hChoice : ∃ b, b ≠ o ∧ b ∈ segment ℝ p q := by
    by_cases h : p = o
    · exact ⟨q, fun hq => hpq (h.trans hq.symm), right_mem_segment ℝ p q⟩
    · exact ⟨p, h, left_mem_segment ℝ p q⟩
  obtain ⟨b, hb, hbSeg⟩ := hChoice
  have hSub := ((convex_segment p q).segment_subset hoi hbSeg).trans hSi
  let T := f ⁻¹' segment ℝ o b
  have hImage : f '' T = segment ℝ o b :=
    image_preimage_eq_of_subset (hSub.trans (by rw [hfRange]))
  have hPre : IsPreconnected T := by
    apply hf.isInducing.isPreconnected_image.mp
    rw [hImage]
    exact (convex_segment o b).isPreconnected
  have hbA : b ∈ range f := hfRange.symm ▸ hSub (right_mem_segment ℝ o b)
  obtain ⟨t, ht⟩ := hbA
  have htT : t ∈ T := by
    change f t ∈ segment ℝ o b
    rw [ht]
    exact right_mem_segment ℝ o b
  have h0T : (0 : unitInterval) ∈ T := by
    change f 0 ∈ segment ℝ o b
    rw [h0]
    exact left_mem_segment ℝ o b
  have htn : t ≠ 0 := by
    intro he
    rw [he] at ht
    exact hb (ht.symm.trans h0)
  have htpos : (0 : unitInterval) < t :=
    lt_of_le_of_ne unitInterval.nonneg' htn.symm
  have hClosed : IsClosed (f '' Icc t (1 : unitInterval)) :=
    (isCompact_Icc.image hf.continuous).isClosed
  have hAvoid : o ∉ f '' Icc t (1 : unitInterval) := by
    rintro ⟨u, hu, huEq⟩
    have hu0 : u = 0 := hf.injective (huEq.trans h0.symm)
    exact htpos.not_ge (hu0 ▸ hu.1)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl o hAvoid
  refine ⟨b, hb, hSub, r, hr, Subset.antisymm ?_ (fun _ hz => ⟨hSub hz.1, hz.2⟩)⟩
  rintro z ⟨hz, hzr⟩
  rw [← hfRange] at hz
  obtain ⟨u, rfl⟩ := hz
  have hut : u ≤ t := by
    by_contra! h
    exact hball hzr ⟨u, ⟨h.le, unitInterval.le_one'⟩, rfl⟩
  have hu := hPre.ordConnected.out h0T htT ⟨unitInterval.nonneg', hut⟩
  exact ⟨hu, hzr⟩
