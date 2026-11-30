-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppedDeficitPreimageV7
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T17:56:15.836366+00:00
-- url     : https://prove2.me/submissions/8ca25d55-4320-4a80-bd85-41a15cc9f152

import Mathlib
import Definitions.hex_75.hex_63.Def_Kyprianou_Ch04_Exercise4_9CertificationV3
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (hProg : IsStronglyProgressive F X) (S : Set ℝ) (hS : MeasurableSet S) (s : NNReal) :
    MeasurableSet[F s] ((fun w => -X (a w) w) ⁻¹' S ∩ {w | τ w ≤ (s : WithTop NNReal)}) := by
  have key : ∀ w, τ w ≤ (s : WithTop NNReal) → (τ w).untopA = a w := by
    intro w hw
    have hf : τ w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hw
    rw [ha w hf, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hdonor := measurableSet_preimage_stoppedValue_inter hProg hτ
    (t := (fun x : ℝ => -x) ⁻¹' S) (measurable_neg hS) s
  have hset : (fun w => -X (a w) w) ⁻¹' S ∩ {w | τ w ≤ (s : WithTop NNReal)}
      = stoppedValue X τ ⁻¹' ((fun x : ℝ => -x) ⁻¹' S) ∩ {w | τ w ≤ (s : WithTop NNReal)} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, stoppedValue]
    constructor
    · rintro ⟨h, hw⟩
      refine ⟨?_, hw⟩
      rw [key w hw]
      exact h
    · rintro ⟨h, hw⟩
      refine ⟨?_, hw⟩
      rw [key w hw] at h
      exact h
  rw [hset]
  exact hdonor
