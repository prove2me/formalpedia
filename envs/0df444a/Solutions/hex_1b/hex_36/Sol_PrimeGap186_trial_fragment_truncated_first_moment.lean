-- Prove2me | solution 1 for PrimeGap186.trial_fragment_truncated_first_moment
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:12:06.394074+00:00
-- url     : https://prove2.me/submissions/96059567-030c-49bb-8a93-42fe733f4b49
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_98.hex_0f.Thm_PrimeGap186_fragment_mass_on_positive
import Theorems.hex_e2.hex_8b.Thm_PrimeGap186_dyadic_mass_balance
import Theorems.hex_0a.hex_0a.Thm_PrimeGap186_trial_fragment_single_band_balance
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PrimeGap186
namespace CapGrid

private theorem finiteProductLaw (μ : ℤ → Measure (FiniteMeasure ℝ)) :
    IsFiniteMeasure (Measure.infinitePi μ) := by
  by_cases h : ∀ i, IsProbabilityMeasure (μ i)
  · let : ∀ i, IsProbabilityMeasure (μ i) := h
    infer_instance
  · rw [Measure.infinitePi, dif_neg h]
    infer_instance

theorem finiteLaw : IsFiniteMeasure trialPhysicalMeasure := by
  let := finiteProductLaw (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) k))
  unfold trialPhysicalMeasure fragmentLaw
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

attribute [local instance] finiteLaw

end CapGrid
end PrimeGap186
end

open PrimeGap186 MeasureTheory
theorem solution :
    let T := fun a : FiniteMeasure ℝ => (a.mass : ℝ) / (trialMesh : ℝ)
    let ν := fun k : ℕ => trialPhysicalMeasure.restrict
      {a : FiniteMeasure ℝ | (a : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ x : ℝ, 0 < x →
      (∫ a, (if T a < x then T a else 0) ∂(ν k)) =
        ∫ a, min (k:ℝ) (max (x - T a) 0) ∂(ν k) := by
  intro T ν k hk x hx
  letI := CapGrid.finiteLaw
  have hh : 0 < (trialMesh:ℝ) := by norm_num [trialMesh]
  have hc : (k:ℝ) * (trialMesh:ℝ) ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [trialMesh]
  have hs : ∀ᵐ (a : FiniteMeasure ℝ) ∂ν k, (a : Measure ℝ) (Set.Ioi 0) = (a : Measure ℝ) Set.univ := by
    apply ae_restrict_of_ae
    unfold trialPhysicalMeasure
    exact Measure.ae_smul_measure (fragment_mass_on_positive _) _
  have ht : ∀ᵐ (a : FiniteMeasure ℝ) ∂ν k, (a : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0 := by
    exact ae_restrict_mem (measurableSet_eq_fun
      ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe) measurable_const)
  exact dyadic_mass_balance (ν k) (trialMesh:ℝ) k x hh (Nat.cast_nonneg _) hc hx hs ht
    (trial_fragment_single_band_balance k hk x hx)
