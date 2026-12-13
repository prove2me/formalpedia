-- Prove2me | solution 1 for RefractedLevy2010.Bridges.measurableCompactUniformVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:18:53.218055+00:00
-- url     : https://prove2.me/submissions/2fa39c59-30c7-4cf5-8d15-6e39557cc6c8

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

/-- Choose one jointly consistent collection of time sections, without making a separate
null-set choice for each time. -/
theorem solution {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℕ → T → Ω → ℝ) (S : T → Set T)
    (hm : ∀ n t, Measurable (M n t))
    (h : ∀ᵐ ω ∂P, ∃ g : T → ℝ,
      (∀ t, Tendsto (fun n => M n t ω) atTop (𝓝 (g t))) ∧
      ∀ t, TendstoUniformlyOn (fun n x => M n x ω) g atTop (S t)) :
    ∃ G : T → Ω → ℝ, (∀ t, Measurable (G t)) ∧
      ∀ᵐ ω ∂P, ∀ t, TendstoUniformlyOn (fun n x => M n x ω) (fun x => G x ω) atTop (S t) := by
  let G (t : T) (ω : Ω) := limUnder atTop (fun n => M n t ω)
  refine ⟨G,fun t => (StronglyMeasurable.limUnder (fun n => (hm n t).stronglyMeasurable)).measurable,?_⟩
  filter_upwards [h] with ω ⟨g,hg,hU⟩
  have e : (fun t => G t ω)=g := funext fun t => (hg t).limUnder_eq
  rw [e]
  exact hU
