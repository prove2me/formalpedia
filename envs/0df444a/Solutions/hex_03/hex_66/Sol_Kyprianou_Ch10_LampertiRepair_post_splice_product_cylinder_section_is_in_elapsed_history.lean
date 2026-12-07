-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.post_splice_product_cylinder_section_is_in_elapsed_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:52:28.604648+00:00
-- url     : https://prove2.me/submissions/85f0bd30-63a8-4fc5-a748-5c2f28bba8f9

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω ξ β ι : Type} [m : MeasurableSpace ξ] [MeasurableSpace β]
    [Countable ι] (F : Filtration ℝ≥0 m)
    (Hs : ℝ≥0 → Ω → β) (D : ℝ≥0 → ξ → β) (had : ∀ s, Measurable[F s] (D s))
    (W : ℝ≥0 → Ω × ξ → β) (L : Ω → ℝ≥0∞)
    (he : ∀ t w z, W t (w,z) = if (L w) < (t : ℝ≥0∞)
      then D (t - (L w).toNNReal) z else Hs t w)
    (w : Ω) (a : ℝ≥0)
    (times : ι → ℝ≥0) (ha : ∀ i, times i ≤ a)
    (B : Set (ι → β)) (hB : MeasurableSet B) :
    MeasurableSet[F (a - (L w).toNNReal)] {z : ξ | (fun i => W (times i) (w,z)) ∈ B} := by
  letI : MeasurableSpace ξ := F (a - (L w).toNNReal)
  apply hB.preimage
  apply measurable_pi_lambda
  intro i
  by_cases h : L w < (times i : ℝ≥0∞)
  · have H : (fun z : ξ => W (times i) (w,z)) = D (times i - (L w).toNNReal) :=
      funext fun z => by rw [he,if_pos h]
    rw [H]
    exact (had _).mono (F.mono (tsub_le_tsub_right (ha i) _)) le_rfl
  · have H : (fun z : ξ => W (times i) (w,z)) = fun _ => Hs (times i) w :=
      funext fun z => by rw [he,if_neg h]
    rw [H]
    exact measurable_const
