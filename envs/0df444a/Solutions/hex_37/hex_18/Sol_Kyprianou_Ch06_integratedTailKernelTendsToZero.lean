-- Prove2me | solution 1 for Kyprianou.Ch06.integratedTailKernelTendsToZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:55:09.69255+00:00
-- url     : https://prove2.me/submissions/989d9f41-e7f5-4cb4-bc39-a1a3048f3429

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

/-- Integrated tail kernel tends to zero with positive Laplace parameter. -/
theorem solution (g : ℝ → ℝ) (hg : Measurable g) (hpos : ∀ t, 0 < t → 0 ≤ g t)
    (hi : IntegrableOn (fun t => (1-Real.exp (-t))*g t) (Ioi 0)) :
    Tendsto (fun q : ℝ => ∫ t in Ioi (0:ℝ), (1-Real.exp (-q*t))*g t)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let m := volume.restrict (Ioi (0:ℝ))
  let f (q t : ℝ) := (1-Real.exp (-q*t))*g t
  have hm : ∀ᵐ t ∂m, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hnear : ∀ᶠ q : ℝ in nhdsWithin 0 (Ioi 0), 0 < q ∧ q ≤ 1 := by
    have h : ∀ᶠ q : ℝ in nhdsWithin 0 (Ioi 0), q < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin,h] with q hq hq1
    exact ⟨hq,hq1.le⟩
  have hlim : ∀ᵐ t ∂m, Tendsto (fun q => f q t)
      (nhdsWithin 0 (Ioi 0)) (nhds (0:ℝ)) := by
    apply Eventually.of_forall
    intro t
    have hc : Continuous (fun q : ℝ => f q t) := by unfold f; fun_prop
    have ht : Tendsto (fun q => f q t) (nhdsWithin 0 (Ioi 0)) (nhds (f 0 t)) :=
      hc.continuousAt.continuousWithinAt
    simpa [f] using ht
  have hbd : ∀ᶠ q in nhdsWithin 0 (Ioi 0), ∀ᵐ t ∂m,
      ‖f q t‖ ≤ (1-Real.exp (-t))*g t := by
    filter_upwards [hnear] with q hq
    filter_upwards [hm] with t ht
    have h1 : 0 ≤ 1-Real.exp (-q*t) := by
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.1.le) ht.le))
    have h2 : 1-Real.exp (-q*t) ≤ 1-Real.exp (-t) := by
      have he : -t ≤ -q*t := by nlinarith
      linarith [Real.exp_le_exp.mpr he]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h1 (hpos t ht))]
    exact mul_le_mul_of_nonneg_right h2 (hpos t ht)
  have hmeas (q : ℝ) : Measurable (f q) :=
    ((measurable_const.sub ((measurable_const.mul measurable_id).exp)).mul hg)
  have hD := tendsto_integral_filter_of_dominated_convergence
    (fun t => (1-Real.exp (-t))*g t)
    (Eventually.of_forall (fun q => (hmeas q).aestronglyMeasurable (μ := m)))
    hbd hi hlim
  simpa [f,m] using hD
