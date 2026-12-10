-- Prove2me | solution 1 for Mata2024.Bridges.translatedSegmentContact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:27:35.787432+00:00
-- url     : https://prove2.me/submissions/7e159d68-4b58-4a64-8ed9-5c151a6b843d

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem solution (A : Measure ℝ) (τ σ : ℝ) (K J : Set ℝ)
    (hK : MeasurableSet K) (hJ : A Jᶜ = 0) (hn : A (Iio 0) = 0)
    (hContact : ∀ s ∈ Ico 0 (σ-τ), s ∈ J → τ+s ∈ K) :
    ((A.restrict (Iio (σ-τ))).map (fun s => τ+s)) Kᶜ = 0 := by
  rw [Measure.map_apply (measurable_const_add τ) hK.compl, Measure.restrict_apply (measurable_const_add τ hK.compl)]
  apply measure_mono_null (t := Jᶜ ∪ Iio 0)
  · intro s hs
    obtain ⟨hsK, hslt⟩ := hs
    by_contra hc
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_Iio, not_lt] at hc
    exact hsK (hContact s ⟨hc.2, hslt⟩ hc.1)
  · exact measure_union_null hJ hn
