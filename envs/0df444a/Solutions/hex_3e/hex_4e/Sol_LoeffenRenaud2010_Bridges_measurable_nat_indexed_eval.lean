-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.measurable_nat_indexed_eval
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:08:35.768834+00:00
-- url     : https://prove2.me/submissions/54858419-06d7-4ceb-8094-4afd13859fd9

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (k : Ω → ℕ) (hk : Measurable k) (f : ℕ → Ω → G)
    (hf : ∀ n, Measurable (f n)) : Measurable (fun w => f (k w) w) := by
  intro s hs
  have : (fun w => f (k w) w) ⁻¹' s = ⋃ n, (k ⁻¹' {n} ∩ f n ⁻¹' s) := by
    ext w; simp
  rw [this]
  exact MeasurableSet.iUnion fun n => (hk (measurableSet_singleton n)).inter (hf n hs)

