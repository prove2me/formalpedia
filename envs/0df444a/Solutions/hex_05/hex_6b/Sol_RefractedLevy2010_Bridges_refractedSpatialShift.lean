-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedSpatialShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:38.493664+00:00
-- url     : https://prove2.me/submissions/b7b5da22-3d2b-4a28-855e-9e01bfe902bf

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x c : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    let V : ℝ≥0 → Ω → ℝ := fun t ω => U t ω + c
    IsSolution X δ (b+c) (x+c) V ∧
      (∀ a, upper V (a+c) = upper U a ∧ lower V (a+c) = lower U a) ∧
      ∀ q (T : Ω → ℝ≥0∞) (B : Set ℝ),
        occupation P V q T B = occupation P U q T ((fun y => y+c) ⁻¹' B) := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω => U t ω + c
  refine ⟨⟨?_,⟨?_,?_,?_⟩,?_⟩,?_,?_⟩
  · intro t
    exact (hU.1 t).add measurable_const
  · exact hU.2.1.1.add measurable_const
  · intro ω t
    exact (hU.2.1.2.1 ω t).add continuousWithinAt_const
  · intro ω t ht
    obtain ⟨l,hl⟩ := hU.2.1.2.2 ω t ht
    exact ⟨l+c,hl.add tendsto_const_nhds⟩
  · filter_upwards [hU.2.2] with ω he
    intro t
    change U t ω + c = (x+c) + X.X t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b+c < U s.toNNReal ω+c then (1 : ℝ) else 0
    simp only [add_lt_add_iff_right]
    rw [he t]
    ring
  · intro a
    constructor <;> funext ω <;> simp only [upper,lower,V,add_lt_add_iff_right]
  · intro q T B
    rfl
