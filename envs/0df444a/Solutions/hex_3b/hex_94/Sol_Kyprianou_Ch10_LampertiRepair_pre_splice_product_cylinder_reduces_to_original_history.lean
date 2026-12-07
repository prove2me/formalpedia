-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.pre_splice_product_cylinder_reduces_to_original_history
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:08:53.235898+00:00
-- url     : https://prove2.me/submissions/100c2fc8-6c8b-4384-a05c-d6184720dd13

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false


theorem solution {Ω ξ β ι : Type} [m : MeasurableSpace Ω] [MeasurableSpace β]
    [Countable ι] (F : Filtration ℝ≥0 m)
    (Hs : ℝ≥0 → Ω → β) (had : ∀ s, Measurable[F s] (Hs s))
    (W : ℝ≥0 → Ω × ξ → β) (L : Ω → ℝ≥0∞)
    (he : ∀ (t : ℝ≥0) w z, (t : ℝ≥0∞) ≤ L w → W t (w,z) = Hs t w)
    (a : ℝ≥0) (hL : MeasurableSet[F a] {w | (a : ℝ≥0∞) ≤ L w})
    (times : ι → ℝ≥0) (ha : ∀ i, times i ≤ a)
    (B : Set (ι → β)) (hB : MeasurableSet B) :
    ∃ A : Set Ω, MeasurableSet[F a] A ∧
      {p : Ω × ξ | (a : ℝ≥0∞) ≤ L p.1 ∧ (fun i => W (times i) p) ∈ B} =
        A ×ˢ (univ : Set ξ) := by
  refine ⟨{w | (a : ℝ≥0∞) ≤ L w} ∩ {w | (fun i => Hs (times i) w) ∈ B}, ?_, ?_⟩
  · refine hL.inter ?_
    have hm : Measurable[F a] (fun w => fun i => Hs (times i) w) := by
      rw [@measurable_pi_iff]
      intro i
      exact (had (times i)).mono (F.mono (ha i)) le_rfl
    exact hm hB
  · ext ⟨w, z⟩
    simp only [mem_setOf_eq, mem_prod, mem_inter_iff, mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : (fun i => W (times i) (w, z)) = fun i => Hs (times i) w := by
        funext i
        exact he _ _ _ (le_trans (by exact_mod_cast ha i) h1)
      rwa [this] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : (fun i => W (times i) (w, z)) = fun i => Hs (times i) w := by
        funext i
        exact he _ _ _ (le_trans (by exact_mod_cast ha i) h1)
      rwa [this]
