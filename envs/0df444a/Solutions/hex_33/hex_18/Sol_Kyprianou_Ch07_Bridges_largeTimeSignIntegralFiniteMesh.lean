-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.largeTimeSignIntegralFiniteMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:35:10.460337+00:00
-- url     : https://prove2.me/submissions/e4410b28-7e39-4bc0-b012-054ab0be864d

import Theorems.hex_1d.hex_cb.Thm_Kyprianou_Ch06_spitzerMeshAveragingKernelBounds
import Theorems.hex_a3.hex_34.Thm_Kyprianou_Ch06_spitzerMeshAverageIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution (f : Real → ENNReal) (hf : Measurable f) (a : Real) (ha : 1 < a)
    (hfin : (∫⁻ t in Ioi (1:Real), ENNReal.ofReal (1/t)*f t) < ⊤) :
    ∃ h ∈ Icc a (2*a), (∑' n : Nat,
      ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)) < ⊤ := by
  let F (h : Real) := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)
  let K (t : Real) := ∑' n : Nat, if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
    then ENNReal.ofReal (1/(n+1:Real)^2) else 0
  have ha0 : 0<a := by linarith
  have hAvg : (∫⁻ h in Icc a (2*a), F h) = ∫⁻ t, K t*f t :=
    Kyprianou.Ch06.spitzerMeshAverageIdentity f hf a ha0
  have hUpper : (∫⁻ h in Icc a (2*a), F h) ≤
      ENNReal.ofReal (4*a)*(∫⁻ t in Ioi (1:Real), ENNReal.ofReal (1/t)*f t) := by
    rw [hAvg,← lintegral_indicator measurableSet_Ioi]
    have hM : Measurable (fun t : Real => ENNReal.ofReal (1/t)*f t) :=
      ((measurable_const.div measurable_id).ennreal_ofReal.mul hf)
    rw [← lintegral_const_mul _ (hM.indicator measurableSet_Ioi)]
    apply lintegral_mono
    intro t
    dsimp only
    by_cases ht : 1<t
    · rw [Set.indicator_of_mem (show t∈Ioi (1:Real) from ht)]
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0≤4*a)]
      apply mul_le_mul_left
      rw [show 4*a*(1/t)=4*a/t by ring]
      exact (Kyprianou.Ch06.spitzerMeshAveragingKernelBounds a t ha0 (by linarith)).1
    · have hk : K t=0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro n
        apply if_neg
        intro hn
        have hna : a ≤ (n+1:Real)*a := by
          nlinarith [Nat.cast_nonneg (α := Real) n]
        linarith [hn.1]
      rw [hk,zero_mul,Set.indicator_of_notMem (show t∉Ioi (1:Real) from ht),mul_zero]
  have hA : (∫⁻ h in Icc a (2*a), F h) < ⊤ :=
    hUpper.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  by_contra! h
  have hle : (∫⁻ _ in Icc a (2*a), (⊤ : ENNReal)) ≤
      ∫⁻ h in Icc a (2*a), F h := by
    apply setLIntegral_mono' measurableSet_Icc
    intro x hx
    exact top_unique (h x hx) |>.ge
  rw [setLIntegral_const, Real.volume_Icc] at hle
  have hpos : ENNReal.ofReal (2*a-a) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  simp [ENNReal.top_mul, hpos] at hle
  exact hA.ne hle
