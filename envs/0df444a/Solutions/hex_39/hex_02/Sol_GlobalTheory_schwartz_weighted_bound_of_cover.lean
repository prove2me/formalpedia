-- Prove2me | solution 1 for GlobalTheory.schwartz_weighted_bound_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:35.467299+00:00
-- url     : https://prove2.me/submissions/ff5fe508-dce0-4f91-97da-fa2b1622eabb

import Mathlib
import Definitions.hex_6e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : SchwartzMap D ℂ) (m n : ℕ) {K R δ η : ℝ} (hR : 0 < R) (t : Set D)
    (hcov : closedBall (0 : D) R ⊆ ⋃ y ∈ t, ball y δ)
    (hη : ∀ y ∈ t, ‖iteratedFDeriv ℝ n g y‖ ≤ η)
    (h1 : SchwartzMap.seminorm ℂ (m + 1) n g ≤ K) (h2 : SchwartzMap.seminorm ℂ 0 (n + 1) g ≤ K) :
    ∀ x : D, ‖x‖ ^ m * ‖iteratedFDeriv ℝ n g x‖ ≤ max (K / R) (R ^ m * (η + K * δ)) := by
  have hlip : ∀ x y : D, ‖iteratedFDeriv ℝ n g y - iteratedFDeriv ℝ n g x‖ ≤ K * ‖y - x‖ := by
    intro x y
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) ?_ ?_ convex_univ
      trivial trivial
    · intro z _
      exact ((g.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) z
    · intro z _
      rw [norm_fderiv_iteratedFDeriv]
      exact (g.norm_iteratedFDeriv_le_seminorm ℂ (n + 1) z).trans h2
  intro x
  rcases le_or_gt ‖x‖ R with hx | hx
  · apply le_max_of_le_right
    have hxm : x ∈ closedBall (0 : D) R := mem_closedBall_zero_iff.2 hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hxm)
    have hd : ‖x - y‖ < δ := by rw [← dist_eq_norm]; exact hxy
    have hK : 0 ≤ K := le_trans (apply_nonneg _ _) h2
    have hb : ‖iteratedFDeriv ℝ n g x‖ ≤ η + K * δ := by
      calc ‖iteratedFDeriv ℝ n g x‖
          = ‖iteratedFDeriv ℝ n g y + (iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y)‖ := by
            congr 1; abel
        _ ≤ ‖iteratedFDeriv ℝ n g y‖ + ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y‖ :=
            norm_add_le _ _
        _ ≤ η + K * ‖x - y‖ := add_le_add (hη y hy) (hlip y x)
        _ ≤ η + K * δ := by gcongr
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx m) hb (norm_nonneg _)
      (pow_nonneg hR.le _)
  · apply le_max_of_le_left
    have hx0 : 0 < ‖x‖ := hR.trans hx
    rw [le_div_iff₀ hR]
    calc ‖x‖ ^ m * ‖iteratedFDeriv ℝ n g x‖ * R ≤ ‖x‖ ^ m * ‖iteratedFDeriv ℝ n g x‖ * ‖x‖ := by
          gcongr
      _ = ‖x‖ ^ (m + 1) * ‖iteratedFDeriv ℝ n g x‖ := by ring
      _ ≤ K := (g.le_seminorm ℂ (m + 1) n x).trans h1
end GlobalTheory
