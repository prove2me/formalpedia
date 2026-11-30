-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_multiclass_continuous_param
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:22.744214+00:00
-- url     : https://prove2.me/submissions/9e7fb9c2-3bd9-415a-a2a0-5a0a76b5ef3e

import Theorems.hex_75.hex_4a.Thm_FoundationsML_MultiClass_margin_bound_multiclass_pointwise_separable

open MeasureTheory FoundationsML.MultiClass

theorem solution
    {X Θ : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [TopologicalSpace Θ] [TopologicalSpace.SeparableSpace Θ] [FirstCountableTopology Θ]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (param : Θ → (X × Fin k → ℝ))
    (hcont : ∀ z : X × Fin k, Continuous (fun θ => param θ z))
    (hHb : ∃ M : ℝ, ∀ θ : Θ, ∀ z : X × Fin k, |param θ z| ≤ M)
    (hHmeas : ∀ θ : Θ, ∀ y : Fin k, Measurable (fun x => param θ (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X =>
      EmpiricalRademacherComplexity (Proj1 (Set.range param)) S))
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ Set.range param, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h +
          (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 (Set.range param)) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  obtain ⟨M, hM⟩ := hHb
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense Θ
  refine margin_bound_multiclass_pointwise_separable D k hk f hf (Set.range param)
    ⟨M, by rintro _ ⟨θ, rfl⟩ z; exact hM θ z⟩
    (by rintro _ ⟨θ, rfl⟩ y; exact hHmeas θ y)
    (param '' T) (hTc.image _) (by rintro _ ⟨θ, -, rfl⟩; exact ⟨θ, rfl⟩) ?_ m hm hHsup ρ hρ δ hδ hδ1
  rintro _ ⟨θ, rfl⟩
  have hθ : θ ∈ closure T := hTd.closure_eq ▸ Set.mem_univ θ
  obtain ⟨u, huT, hu⟩ := mem_closure_iff_seq_limit.1 hθ
  exact ⟨fun n => param (u n), fun n => ⟨u n, huT n, rfl⟩,
    fun z => ((hcont z).tendsto θ).comp hu⟩
