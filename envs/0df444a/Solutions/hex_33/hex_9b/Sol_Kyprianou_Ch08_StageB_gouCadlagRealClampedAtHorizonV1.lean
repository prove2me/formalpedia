-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gouCadlagRealClampedAtHorizonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:19:24.367813+00:00
-- url     : https://prove2.me/submissions/7feba4c8-dc70-40ba-af61-141b59a1271c

import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal
set_option autoImplicit false

private theorem rightContinuousRealMeasurable (f : ℝ → ℝ)
    (hf : ∀ x, ContinuousWithinAt f (Ici x) x) : Measurable f := by
  let r (n : ℕ) (x : ℝ) : ℝ :=
    ((⌊x * ((n : ℝ) + 1)⌋ : ℤ) + 1 : ℤ) / ((n : ℝ) + 1)
  have hm (n : ℕ) : Measurable (fun x => f (r n x)) := by
    exact (measurable_of_countable
      (fun k : ℤ => f (((k + 1 : ℤ) : ℝ) / ((n : ℝ) + 1)))).comp
      (Int.measurable_floor.comp (measurable_id.mul measurable_const))
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun x => ?_)
  have hN (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hlo (n : ℕ) : x ≤ r n x := by
    change x ≤ ((⌊x * ((n : ℝ) + 1)⌋ + 1 : ℤ) : ℝ) / ((n : ℝ) + 1)
    exact (le_div_iff₀ (hN n)).2 (by exact_mod_cast (Int.lt_floor_add_one (x * ((n : ℝ)+1))).le)
  have hhi (n : ℕ) : r n x ≤ x + 1 / ((n : ℝ) + 1) := by
    apply (div_le_iff₀ (hN n)).2
    calc
      ((⌊x * ((n : ℝ)+1)⌋ + 1 : ℤ) : ℝ) ≤ x * ((n : ℝ)+1) + 1 := by
        simpa only [Int.cast_add, Int.cast_one] using
          add_le_add (Int.floor_le (x * ((n : ℝ)+1))) (le_rfl : (1 : ℝ) ≤ 1)
      _ = (x + 1 / ((n : ℝ)+1)) * ((n : ℝ)+1) := by
        rw [add_mul, div_mul_cancel₀ _ (hN n).ne']
  have hTop : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ)+1)) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr : Tendsto (fun n => r n x) atTop (𝓝[Ici x] x) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop hlo hhi,
        Eventually.of_forall hlo⟩
  exact (hf x).tendsto.comp hr

theorem solution (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    let F : ℝ → ℝ := fun s => f (min s.toNNReal T)
    ∃ B : ℝ, Measurable F ∧ (∀ s, ContinuousWithinAt F (Ici s) s) ∧
      ∀ s, |F s| ≤ B := by
  dsimp only
  let r : ℝ → ℝ≥0 := fun s => min s.toNNReal T
  have hr : Continuous r := continuous_real_toNNReal.min continuous_const
  have hm : Monotone r := fun _ _ h => min_le_min_right _ (Real.toNNReal_mono h)
  have hR (s : ℝ) : ContinuousWithinAt (fun x => f (r x)) (Ici s) s :=
    (hf (r s)).1.comp hr.continuousWithinAt (fun _ hx => hm hx)
  have hAbs : IsCadlag (fun x => |f x|) := by
    intro s
    refine ⟨continuous_abs.continuousAt.comp_continuousWithinAt (hf s).1, ?_⟩
    obtain ⟨v, hv⟩ := (hf s).2
    exact ⟨|v|, (continuous_abs.tendsto v).comp hv⟩
  obtain ⟨B, hB⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun x => |f x|) hAbs T
  refine ⟨B, rightContinuousRealMeasurable _ hR, hR, ?_⟩
  intro s
  exact hB ⟨r s, min_le_right _ _, rfl⟩
