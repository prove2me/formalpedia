-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.occupationIdentityWindows
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:46.623612+00:00
-- url     : https://prove2.me/submissions/265c51a1-2be4-42f3-aea0-b5d949c0cf0c

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Integrate the occupation identity over positive windows using boundedness and measurability of the creeping probability. Rewrite the interval potential mass as a difference of strict tails. -/
theorem solution
    (V : Measure ℝ) [IsFiniteMeasure V] (p : ℝ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ p x ∧ p x ≤ 1)
    (hm : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V.restrict (Ioi 0)) :
    ∀ x y : ℝ, 0 < x → x < y → IntegrableOn p (Ioo x y) ∧
      (∫ t in Ioo x y, p t) = d*((V (Ioi x)).toReal-(V (Ioi y)).toReal) := by
  intro x y hx hxy
  have hsub : Ioc x y ⊆ Ioi 0 := fun z hz => hx.trans hz.1
  have hmeas : AEMeasurable p (volume.restrict (Ioc x y)) := by
    apply hm.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
    rw [if_pos (show 0 < z from hsub hz)]
  have hi : IntegrableOn p (Ioc x y) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (hp z (hsub hz)).1]
    exact (hp z (hsub hz)).2
  have hn : 0 ≤ᵐ[volume.restrict (Ioc x y)] p := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
    exact (hp z (hsub hz)).1
  have hM := congrArg (fun M : Measure ℝ => M (Ioc x y)) hId
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub] at hM
  have hr := congrArg ENNReal.toReal hM
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hd] at hr
  have hdiff : V (Ioc x y) = V (Ioi x) - V (Ioi y) := by
    rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hxy.le)
      measurableSet_Ioi.nullMeasurableSet (measure_ne_top V _)]
  refine ⟨hi.mono_set Ioo_subset_Ioc_self,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,hr,hdiff,
    ENNReal.toReal_sub_of_le (measure_mono (Ioi_subset_Ioi hxy.le)) (measure_ne_top V _)]
