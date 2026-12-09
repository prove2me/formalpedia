-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedAveragePosAndGrowth
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:26.461469+00:00
-- url     : https://prove2.me/submissions/ff02881b-314a-452d-a0e9-760332eda6f7

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, 0 < y) (hmass : 0 < ν (Ioi (0 : ℝ)))
    (hf : ∀ x > 0, 0 < f x) (hTop : Tendsto f atTop atTop)
    (hI : ∀ x ≥ 0, Integrable (fun y => f (x+y)) ν) :
    (∀ x ≥ 0, 0 < ∫ y, f (x+y) ∂ν) ∧ Tendsto (fun x => ∫ y, f (x+y) ∂ν) atTop atTop := by
  letI : NeZero ν := ⟨fun h => hmass.ne' (by rw [h]; simp)⟩
  have hm : 0 < ν.real univ := measureReal_univ_pos
  refine ⟨?_,?_⟩
  · intro x hx
    have hP (y : ℝ) (hy : 0 < y) : 0 < f (x+y) := hf _ (add_pos_of_nonneg_of_pos hx hy)
    exact (integral_pos_iff_support_of_nonneg_ae
      (hν.mono fun y hy => (hP y hy).le) (hI x hx)).2
      (hmass.trans_le (measure_mono fun y hy => (hP y hy).ne'))
  · apply tendsto_atTop.2
    intro M
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_atTop.1 hTop) (M/ν.real univ))
    filter_upwards [eventually_ge_atTop (max 0 R)] with x hx
    have h0 : 0 ≤ x := (le_max_left 0 R).trans hx
    have hxR : R ≤ x := (le_max_right 0 R).trans hx
    have hp : ∀ᵐ y ∂ν, M/ν.real univ ≤ f (x+y) := by
      exact hν.mono fun y hy => hR _ (hxR.trans (le_add_of_nonneg_right hy.le))
    have hbig := integral_mono_ae (integrable_const (M/ν.real univ)) (hI x h0) hp
    rw [integral_const, smul_eq_mul] at hbig
    rwa [show ν.real univ*(M/ν.real univ)=M by field_simp [hm.ne']] at hbig
