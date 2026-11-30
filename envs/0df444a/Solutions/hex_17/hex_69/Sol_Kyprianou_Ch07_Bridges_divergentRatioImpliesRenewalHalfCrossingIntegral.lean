-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.divergentRatioImpliesRenewalHalfCrossingIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:01:52.847721+00:00
-- url     : https://prove2.me/submissions/61076f49-0299-45ed-b9f4-2a8035fd3224

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (F : Measure Real) (m U : Real → ENNReal)
    (hm : Monotone m) (hFin : ∀ x, 0 < x → m x < ⊤)
    (hPos : ∀ x, 0 < x → 0 < m x)
    (hLower : ∀ x, 0 < x → ENNReal.ofReal x ≤ m x*U x)
    (hD : (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x/m x ∂F)=⊤) :
    (∫⁻ x in Ioi (0:Real),U (x/2) ∂F)=⊤ := by
  have hpt : ∀ᵐ x ∂(F.restrict (Ioi (0:Real))),
      (1/2:ENNReal)*(ENNReal.ofReal x/m x) ≤ U (x/2) := by
    filter_upwards [ae_restrict_mem (μ:=F) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hh : 0 < x/2 := by positivity
    have hmono : m (x/2)≤m x := hm (by linarith)
    have he : ENNReal.ofReal (x/2)=(1/2:ENNReal)*ENNReal.ofReal x := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:Real)<2)]
      norm_num
      exact mul_comm _ _
    have hB : ENNReal.ofReal (x/2)≤U (x/2)*m x := by
      calc
        _ ≤ m (x/2)*U (x/2) := hLower _ hh
        _ ≤ m x*U (x/2) := by gcongr
        _ = _ := mul_comm _ _
    rw [he] at hB
    have hb : (1/2:ENNReal)*ENNReal.ofReal x/m x≤U (x/2) := by
      exact (ENNReal.div_le_iff (hPos x hx').ne' (hFin x hx').ne).2 hB
    simpa only [div_eq_mul_inv,mul_assoc] using hb
  have h := lintegral_mono_ae hpt
  rw [lintegral_const_mul' _ _ (by norm_num),hD,ENNReal.mul_top (by norm_num)] at h
  exact top_unique h
