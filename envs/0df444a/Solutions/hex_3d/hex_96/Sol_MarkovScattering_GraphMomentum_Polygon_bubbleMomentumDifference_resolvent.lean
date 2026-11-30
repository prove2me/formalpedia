-- Prove2me | solution 1 for MarkovScattering.GraphMomentum.Polygon.bubbleMomentumDifference_resolvent
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:25:11.129654+00:00
-- url     : https://prove2.me/submissions/dc84e3a1-3bd8-433e-80f0-a21d07787d8c

import Definitions.hex_db.hex_1b.Def_MarkovScattering_MomentumSubtractedBubble

set_option autoImplicit false
open MeasureTheory MarkovScattering.GraphMomentum.Polygon
open scoped BigOperators
noncomputable section

theorem solution {b : ℝ} (hb : 0 < b)
    (a : ℝ) (p k : Fin 4 → ℝ) :
    bubbleMomentumDifference a b p k =
      -bubbleShiftNumerator p k * (ordinaryBubblePropagator a k * ordinaryBubblePropagator b (k+p) * ordinaryBubblePropagator b k) := by
  have hn : (∑ j : Fin 4, ((k+p) j)^2) - (∑ j, (k j)^2) = bubbleShiftNumerator p k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply]
    ring
  have h₀ : b^2 + ∑ j, (k j)^2 ≠ 0 := by positivity
  have h₁ : b^2 + ∑ j, ((k+p) j)^2 ≠ 0 := by positivity
  unfold bubbleMomentumDifference
  have he : ordinaryBubblePropagator b (k+p) - ordinaryBubblePropagator b k = -bubbleShiftNumerator p k * (ordinaryBubblePropagator b (k+p) * ordinaryBubblePropagator b k) := by
    unfold ordinaryBubblePropagator
    field_simp [h₀, h₁]
    linarith only [hn]
  rw [he]
  ring
