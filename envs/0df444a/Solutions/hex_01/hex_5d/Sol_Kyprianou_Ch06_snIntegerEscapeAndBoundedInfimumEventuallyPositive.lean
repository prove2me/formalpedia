-- Prove2me | solution 1 for Kyprianou.Ch06.snIntegerEscapeAndBoundedInfimumEventuallyPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:04:51.85526+00:00
-- url     : https://prove2.me/submissions/5711b1b3-38e2-4376-959d-f6a335ada7a1

import Theorems.hex_6a.hex_8e.Thm_Kyprianou_Ch06_rationalPathInfimumMeasurableLowerBound
import Theorems.hex_8b.hex_45.Thm_Kyprianou_Ch06_divergingCoordinateStationaryOffsetNullEvent
import Theorems.hex_f7.hex_f7.Thm_AvramDividend_Classical_levy_shiftedFuturePath_stationary_law
import Theorems.hex_12.hex_78.Thm_AvramDividend_Classical_levy_shiftedIncrements_rightContinuous
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A diverging integer skeleton and a finite perpetual infimum force eventual positivity. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal mOmega) (L : SpectrallyNegativeLevy P F)
    (hAtop : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => L.X (n:NNReal) w) atTop atTop)
    (hBdd : ∀ᵐ w ∂P, BddBelow (range (fun t : NNReal => L.X t w))) :
    ∀ᵐ w ∂P, ∃ b : NNReal, ∀ t > b, 0 < L.X t w := by
  let g : (NNReal → ℝ) → ℝ := fun f => ⨅ q : ℚ, f ((q:ℝ).toNNReal)
  obtain ⟨hg,hgLower⟩ := rationalPathInfimumMeasurableLowerBound
  change Measurable g at hg
  let A : ℕ → Omega → ℝ := fun n w => L.X (n:NNReal) w
  let Y (n : ℕ) (w : Omega) (t : NNReal) := L.X ((n:NNReal)+t) w-L.X (n:NNReal) w
  let B : ℕ → Omega → ℝ := fun n w => g (Y n w)
  have hX (t : NNReal) : Measurable (L.X t) := (L.adapted t).mono (F.le t) le_rfl
  have hY (n : ℕ) : Measurable (Y n) :=
    measurable_pi_lambda _ (fun t => (hX _).sub (hX _))
  have hB (n : ℕ) : Measurable (B n) := hg.comp (hY n)
  have hLaw (n : ℕ) : IdentDistrib (B n) (B 0) P P := by
    refine ⟨(hB n).aemeasurable,(hB 0).aemeasurable,?_⟩
    change Measure.map (g ∘ Y n) P = Measure.map (g ∘ Y 0) P
    rw [← Measure.map_map hg (hY n),← Measure.map_map hg (hY 0)]
    rw [show Measure.map (Y n) P = Measure.map (fun w t => L.X t w) P from
      levy_shiftedFuturePath_stationary_law L (n:NNReal)]
    rw [show Measure.map (Y 0) P = Measure.map (fun w t => L.X t w) P by
      simpa [Y] using levy_shiftedFuturePath_stationary_law L (0:NNReal)]
  rw [ae_iff]
  let E : Set Omega := {w | ¬ ∃ b : NNReal, ∀ t > b, 0 < L.X t w}
  change P E = 0
  apply divergingCoordinateStationaryOffsetNullEvent P A B (fun n => hX _) hB hAtop hLaw E
  intro n
  filter_upwards [hBdd] with w hw
  intro he
  have hbad : ∃ t : NNReal, (n:NNReal) < t ∧ L.X t w ≤ 0 := by
    have hh := he
    change ¬ ∃ b : NNReal, ∀ t > b, 0 < L.X t w at hh
    push Not at hh
    exact hh (n:NNReal)
  obtain ⟨t,ht,htX⟩ := hbad
  obtain ⟨a,ha⟩ := hw
  have hbound : BddBelow (range (Y n w)) := by
    refine ⟨a-L.X (n:NNReal) w,?_⟩
    rintro _ ⟨s,rfl⟩
    exact sub_le_sub_right (ha ⟨_,rfl⟩) _
  have hlo := hgLower (Y n w) hbound (levy_shiftedIncrements_rightContinuous L w (n:NNReal))
    (t-(n:NNReal))
  change B n w ≤ L.X ((n:NNReal)+(t-(n:NNReal))) w-L.X (n:NNReal) w at hlo
  rw [add_comm (n:NNReal),tsub_add_cancel_of_le ht.le] at hlo
  change L.X (n:NNReal) w + B n w ≤ 0
  linarith
