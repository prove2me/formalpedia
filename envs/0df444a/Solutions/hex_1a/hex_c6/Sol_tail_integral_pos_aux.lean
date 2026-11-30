-- Prove2me | solution 1 for tail_integral_pos_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:01.347013+00:00
-- url     : https://prove2.me/submissions/c6413f9a-8b41-42fc-868e-d72e31bcc965

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_4d.hex_99.Thm_spectralTail_holL_ge

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    (hk : 0 < k) (m : ℕ) :
    0 < ∫⁻ r in Ico 0 1, spectralTail m (holL G k r) := by
  obtain ⟨c, hc, η, hη, h⟩ := spectralTail_holL_ge k hG hinj hk m
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  set η' := min η (1 / 2) with hη'
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hsub : Ioo (1 / 2 - η') (1 / 2 + η') ⊆ Ico (0 : ℝ) 1 := by
    intro s hs
    have h1 : η' ≤ 1 / 2 := min_le_right _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hbd : ∀ s ∈ Ioo (1 / 2 - η') (1 / 2 + η'),
      ENNReal.ofReal c ≤ spectralTail m (holL G k s) := by
    intro s hs
    refine h s (hsub hs) ?_ k (by simpa using hη)
    have h1 : η' ≤ η := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  calc (0 : ENNReal) < ENNReal.ofReal c * volume (Ioo (1 / 2 - η') (1 / 2 + η')) := by
        rw [Real.volume_Ioo]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne'
          (ENNReal.ofReal_pos.2 (by linarith)).ne'
    _ = ∫⁻ _ in Ioo (1 / 2 - η') (1 / 2 + η'), ENNReal.ofReal c := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ r in Ioo (1 / 2 - η') (1 / 2 + η'), spectralTail m (holL G k r) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hbd))
    _ ≤ ∫⁻ r in Ico 0 1, spectralTail m (holL G k r) := lintegral_mono_set hsub
