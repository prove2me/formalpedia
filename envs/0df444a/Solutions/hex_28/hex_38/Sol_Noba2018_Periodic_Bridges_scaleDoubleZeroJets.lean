-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scaleDoubleZeroJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:57:42.804737+00:00
-- url     : https://prove2.me/submissions/10385e75-35be-458e-ad83-530b6fb503be

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ)
    (hNeg : ∀ t < 0, V t = 0) (hn : ∀ t ≥ 0, 0 ≤ V t)
    (hC : ContinuousOn V (Ici 0)) (hm : MonotoneOn V (Ici 0)) :
    (∀ t ≤ 0, Wdouble V t = 0) ∧ deriv (Wdouble V) 0 = 0 ∧
    (V 0 = 0 → iteratedDeriv 2 (Wdouble V) 0 = 0) := by
  obtain ⟨hM,_,hB0,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal V hNeg hn hm
  obtain ⟨hBC,_,hD⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hNeg hn hC hm
  have B0 : Wbar V 0 = 0 := by simp [Wbar]
  refine ⟨?_,by rw [(hD 0).deriv,B0],?_⟩
  · intro t ht
    have H : EqOn (Wbar V) (fun _ => 0) (Ioo t (0:ℝ)) := fun y hy => hB0 y hy.2
    change (∫ y in (0:ℝ)..t, Wbar V y) = 0
    rw [intervalIntegral.integral_of_ge ht,integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo H,integral_zero,neg_zero]
  · intro hV0
    have hLeft : ContinuousWithinAt V (Iic 0) 0 := by
      apply (continuousWithinAt_congr (f := fun _ : ℝ => (0 : ℝ)) (g := V) ?_ hV0).2
        continuousWithinAt_const
      intro y hy
      rcases lt_or_eq_of_le (show y ≤ 0 from hy) with h | h
      · exact hNeg y h
      · rw [h,hV0]
    have hBoth : ContinuousAt V 0 := by
      simpa only [Iic_union_Ici,continuousWithinAt_univ] using
        hLeft.union (hC 0 (mem_Ici.mpr le_rfl))
    have hBD : HasDerivAt (Wbar V) (V 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hM.intervalIntegrable (a := 0) (b := 0))
        hM.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hBoth
    rw [show iteratedDeriv 2 (Wdouble V) = deriv (deriv (Wdouble V)) by
      simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := Wdouble V)),
      funext (fun z => (hD z).deriv),hBD.deriv,hV0]
