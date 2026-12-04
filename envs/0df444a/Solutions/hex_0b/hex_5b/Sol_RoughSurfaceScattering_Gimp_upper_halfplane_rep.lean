-- Prove2me | solution 1 for RoughSurfaceScattering.Gimp_upper_halfplane_rep
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T04:34:02.810598+00:00
-- url     : https://prove2.me/submissions/9d8e5a32-0024-4a09-9271-02a72e1a7bd5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_6d.hex_3d.Thm_RoughSurfaceScattering_Gimp_source_uprc
import Theorems.hex_7d.hex_ce.Thm_RoughSurfaceScattering_uprc_lemma24
import Theorems.hex_ce.hex_12.Thm_RoughSurfaceScattering_Gimp_contDiffAt_offdiag

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (a h : ℝ) (y : R2)
    (hay : a < y 1) (hyh : y 1 < h) (x : R2) (hx : h < x 1) :
    Gimp k a 1 x y = 2 * ∫ t, dPhi_dy2 k x (pt t h) * Gimp k a 1 (pt t h) y ∧
    ∀ v : R2, fderiv ℝ (fun y' => Gimp k a 1 x y') y v =
      2 * ∫ t, dPhi_dy2 k x (pt t h) * fderiv ℝ (fun y' => Gimp k a 1 (pt t h) y') y v := by
  set H := (y 1 + h) / 2 with hHdef
  have hyH : y 1 < H := by rw [hHdef]; linarith
  have hHh : H < h := by rw [hHdef]; linarith
  obtain ⟨⟨b0, u0⟩, hd⟩ := Gimp_source_uprc k hk a y hay H hyH
  have c0 : ContDiffOn ℝ 2 (fun x => Gimp k a 1 x y) (Uplus H) := by
    intro z hz
    have hz' : H < z 1 := hz
    have hzy : z ≠ y := by
      intro e; rw [e] at hz'; linarith
    have hca := Gimp_contDiffAt_offdiag k hk a z y hzy (by linarith) hay
    have hpair : ContDiffAt ℝ 2 (fun w : R2 => (w, y)) z :=
      (contDiffAt_id.prodMk contDiffAt_const)
    exact (hca.comp z hpair).contDiffWithinAt
  have hxU : x ∈ Uplus h := hx
  refine ⟨uprc_lemma24 k hk H _ c0 u0.1 b0 ?_ h hHh x hxU, fun v => ?_⟩
  · obtain ⟨h0, φ, hφ, -, hr⟩ := u0.2
    exact ⟨h0, φ, hφ, hr⟩
  · obtain ⟨c1, b1, u1⟩ := hd v
    refine uprc_lemma24 k hk H _ c1 u1.1 b1 ?_ h hHh x hxU
    obtain ⟨h0, φ, hφ, -, hr⟩ := u1.2
    exact ⟨h0, φ, hφ, hr⟩
