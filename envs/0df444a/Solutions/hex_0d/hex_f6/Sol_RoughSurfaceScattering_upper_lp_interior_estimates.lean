-- Prove2me | solution 1 for RoughSurfaceScattering.upper_lp_interior_estimates
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T08:28:28.161656+00:00
-- url     : https://prove2.me/submissions/4799728e-bad6-420f-9f89-61bede4e4096
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_07.hex_7d.Thm_RoughSurfaceScattering_upper_double_layer_interior_estimate
import Theorems.hex_e2.hex_3b.Thm_RoughSurfaceScattering_upper_single_layer_interior_estimate

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    (∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ,
        (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
          ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
          ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ) ∧
        (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
          ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
          ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ)) := by
  intro hfin D0 ho hb hs
  obtain ⟨C1, h1⟩ :=
    upper_double_layer_interior_estimate f hf k hk α hα0 hα1 a ha hfin D0 ho hb hs
  obtain ⟨C2, h2⟩ :=
    upper_single_layer_interior_estimate f hf k hk α hα0 hα1 a ha hfin D0 ho hb hs
  have h0 : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ → E), 0 ≤ holderNorm0 f α g :=
    fun g => add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
      (Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hs0 : ∀ g : ℝ → ℂ, 0 ≤ supNormGam g := fun g => Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨max C1 C2, fun φ hφ x hx => ?_, fun ψ hψ x hx => ?_⟩
  · obtain ⟨e1, e2⟩ := h1 φ hφ x hx
    have hn : 0 ≤ holderNorm1 f α φ := add_nonneg (hs0 φ) (h0 _)
    exact ⟨e1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn),
      e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)⟩
  · obtain ⟨e1, e2⟩ := h2 ψ hψ x hx
    have hn : 0 ≤ holderNorm0 f α ψ := h0 ψ
    exact ⟨e1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn),
      e2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)⟩
