-- Prove2me | solution 1 for RoughSurfaceScattering.uprc_rep_every_height
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T12:32:35.797912+00:00
-- url     : https://prove2.me/submissions/b781f52b-fb31-4706-a71b-f120f69ddfad
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_7d.hex_ce.Thm_RoughSurfaceScattering_uprc_lemma24

open MeasureTheory
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (H : ℝ) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v (Uplus H)) (hH : IsHelmholtzOn (Uplus H) k v)
    (hb : ∀ a : ℝ, ∃ C : ℝ, ∀ x ∈ Uplus H, x 1 ≤ a → ‖v x‖ ≤ C)
    (hrep : ∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧
      ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) :
    ∀ h1 : ℝ, H < h1 → ∃ φ : ℝ → ℂ, MemLp φ ⊤ volume ∧
      ∀ x ∈ Uplus h1, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h1) * φ t := by
  intro h1 hh1
  have hpt1 : ∀ t, (pt t h1 : R2) 1 = h1 := fun t => by simp [pt]
  have hmem : ∀ t, (pt t h1 : R2) ∈ Uplus H := fun t => by
    show H < (pt t h1 : R2) 1; rw [hpt1]; exact hh1
  have hcl : Continuous fun t : ℝ => (pt t h1 : R2) := by
    unfold pt
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hcont : Continuous fun t => v (pt t h1) :=
    hv.continuousOn.comp_continuous hcl hmem
  obtain ⟨C, hC⟩ := hb h1
  refine ⟨fun t => v (pt t h1), ?_, uprc_lemma24 k hk H v hv hH hb hrep h1 hh1⟩
  exact memLp_top_of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun t => hC _ (hmem t) (le_of_eq (hpt1 t)))
