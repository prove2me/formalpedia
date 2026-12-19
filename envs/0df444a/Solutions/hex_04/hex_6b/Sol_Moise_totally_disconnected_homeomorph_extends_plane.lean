-- Prove2me | solution 1 for Moise.totally_disconnected_homeomorph_extends_plane
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:05:22.975977+00:00
-- url     : https://prove2.me/submissions/3463a1b1-80d8-422f-bcc0-bd6bfa65cfd1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
import Theorems.hex_f9.hex_34.Thm_compact_totally_disconnected_plane_subset_arc
import Theorems.hex_9a.hex_e0.Thm_arc_in_plane_tame
import Theorems.hex_8d.hex_7d.Thm_Moise_homeomorph_extends_plane_on_axis

set_option autoImplicit false
open Moise

theorem solution
    (M M' : Set (EuclideanSpace ℝ (Fin 2)))
    (hM_comp : IsCompact M) (hM'_comp : IsCompact M')
    (hM_disc : IsTotallyDisconnected M) (hM'_disc : IsTotallyDisconnected M')
    (f : M ≃ₜ M') :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : M, F x.1 = (f x).1 := by
  obtain ⟨g1, hg1, hs1⟩ := _root_.compact_totally_disconnected_plane_subset_arc M hM_comp hM_disc
  obtain ⟨g2, hg2, hs2⟩ := _root_.compact_totally_disconnected_plane_subset_arc M' hM'_comp hM'_disc
  obtain ⟨h1, hh1⟩ := _root_.arc_in_plane_tame g1 hg1
  obtain ⟨h2, hh2⟩ := _root_.arc_in_plane_tame g2 hg2
  let e : (h1 '' M) ≃ₜ (h2 '' M') :=
    ((h1.image M).symm.trans f).trans (h2.image M')
  obtain ⟨G, hG⟩ := Moise.homeomorph_extends_plane_on_axis (h1 '' M) (h2 '' M')
    (hM_comp.image h1.continuous) (hM'_comp.image h2.continuous)
    ((h1.isEmbedding.isTotallyDisconnected_image).2 hM_disc)
    ((h2.isEmbedding.isTotallyDisconnected_image).2 hM'_disc)
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, ht⟩ := hs1 hx
      rw [← ht]; exact hh1 t)
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, ht⟩ := hs2 hx
      rw [← ht]; exact hh2 t)
    e
  refine ⟨(h1.trans G).trans h2.symm, fun x => ?_⟩
  have := hG ⟨h1 x.1, x.1, x.2, rfl⟩
  simp only [Homeomorph.trans_apply]
  rw [this]
  have h3 : (h1.image M).symm ⟨h1 x.1, x.1, x.2, rfl⟩ = x := by
    apply (h1.image M).injective
    rw [Homeomorph.apply_symm_apply]; exact Subtype.ext rfl
  simp [e, h3]
