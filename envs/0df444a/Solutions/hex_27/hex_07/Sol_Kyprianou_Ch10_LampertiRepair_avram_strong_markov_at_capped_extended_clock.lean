-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.avram_strong_markov_at_capped_extended_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:19:37.943757+00:00
-- url     : https://prove2.me/submissions/8081f060-95eb-4dd5-9627-5d72724171db

import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (L : SpectrallyNegativeLevy P F)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ)
    (A : Set Ω) (hA : ∀ r : ℝ≥0, MeasurableSet[F r] (A ∩ {w | θ w ≤ (r : ℝ≥0∞)}))
    (n : ℝ≥0) :
    let τ := fun w => (min (θ w) (n : ℝ≥0∞)).toNNReal
    let B := A ∩ {w | θ w ≤ (n : ℝ≥0∞)}
    P.map (fun w => (B.indicator (fun _ : Ω => (1 : ℝ)) w,
       fun t : ℝ≥0 => L.X (τ w + t) w - L.X (τ w) w)) =
       (P.map (B.indicator (fun _ : Ω => (1 : ℝ)))).prod
         (P.map (fun w t => L.X t w)) := by
  dsimp only
  let τ := fun w => (min (θ w) (n : ℝ≥0∞)).toNNReal
  let B := A ∩ {w | θ w ≤ (n : ℝ≥0∞)}
  have hτ (w : Ω) : (τ w : ℝ≥0∞) = min (θ w) (n : ℝ≥0∞) :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hEvents (r : ℝ≥0) :
      {w | τ w ≤ r} = if n ≤ r then univ else {w | θ w ≤ (r : ℝ≥0∞)} := by
    ext w
    change τ w ≤ r ↔ _
    rw [← ENNReal.coe_le_coe, hτ]
    by_cases h : n ≤ r
    · simp [h, min_le_iff]
    · simp [h, min_le_iff]
  have hτstop (r : ℝ≥0) : MeasurableSet[F r] {w | τ w ≤ r} := by
    rw [hEvents]
    split_ifs
    · exact MeasurableSet.univ
    · exact hθ r
  have hB (r : ℝ≥0) : MeasurableSet[F r] (B ∩ {w | τ w ≤ r}) := by
    rw [hEvents]
    split_ifs with h
    · rw [inter_univ]
      exact F.mono h _ (hA n)
    · have hEq : B ∩ {w | θ w ≤ (r : ℝ≥0∞)} = A ∩ {w | θ w ≤ (r : ℝ≥0∞)} := by
        ext w
        simp only [B, mem_inter_iff, mem_setOf_eq]
        exact ⟨fun hw => ⟨hw.1.1,hw.2⟩,
          fun hw => ⟨⟨hw.1,hw.2.trans (ENNReal.coe_le_coe.mpr (le_of_not_ge h))⟩,hw.2⟩⟩
      rw [hEq]
      exact hA r
  exact AvramDividend.Classical.levy_strongMarkov_shiftedPath_indep_stoppedEvent L τ hτstop B hB
