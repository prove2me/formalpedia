-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_8
-- status  : ACCEPTED   (disprove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T07:00:53.57132+00:00
-- url     : https://prove2.me/submissions/5b098ce1-2204-4323-9b14-6b2eee766273

import Mathlib
import Definitions.hex_a8.hex_7e.Def_Kyprianou_Ch09_AppellSource
open MeasureTheory

noncomputable def Q2 (x : ℝ) : ℝ := if 0 < x then x ^ 2 + 1 else x ^ 2

theorem Q2_not_diff : ¬ DifferentiableAt ℝ Q2 0 := by
  intro h
  have hc := h.continuousAt
  have : Filter.Tendsto Q2 (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ 2 + 1)) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2 + 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ 2 + 1)) :=
      ((continuous_pow 2).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [Q2, show (0:ℝ) < x from hx]
  have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have := tendsto_nhds_unique h2 this
  simp [Q2] at this

theorem deriv_Q2 (x : ℝ) : deriv Q2 x = 2 * x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : Q2 =ᶠ[nhds x] fun y => y ^ 2 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [Q2, not_lt.mpr (le_of_lt (Set.mem_Iio.mp hy))]
    rw [this.deriv_eq]; simp
  · rw [deriv_zero_of_not_differentiableAt Q2_not_diff]; ring
  · have : Q2 =ᶠ[nhds x] fun y => y ^ 2 + 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [Q2, show (0:ℝ) < y from hy]
    rw [this.deriv_eq]; simp

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
    Kyprianou.Ch09.B1.lemma98_appellMeanValue_Statement P) := by
  intro h
  let Q : ℕ → ℝ → ℝ := fun k x => if k = 0 then 1 else if k = 1 then x else if k = 2 then Q2 x else 0
  have hQ : Kyprianou.Ch09.B1.IsAppellUpTo (Measure.dirac (PUnit.unit : PUnit.{1}))
      (fun _ => (0:ℝ)) 2 Q := by
    refine ⟨fun x => by simp [Q], ?_, ?_⟩
    · intro k hk x
      interval_cases k
      · simp [Q]
      · simp only [Q]; simp [deriv_Q2]; norm_num
    · intro k hk1 hk2
      refine ⟨integrable_const _, ?_⟩
      interval_cases k <;> simp [Q, Q2]
  have := h (Measure.dirac (PUnit.unit : PUnit.{1})) (fun _ => 0) measurable_const 2 (by norm_num)
    (Filter.Eventually.of_forall fun _ => le_refl _) (integrable_const _) Q hQ 1
  simp [Q, Q2] at this

