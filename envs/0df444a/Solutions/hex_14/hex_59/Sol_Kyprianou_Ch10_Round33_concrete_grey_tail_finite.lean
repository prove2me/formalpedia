-- Prove2me | solution 1 for Kyprianou.Ch10.Round33.concrete_grey_tail_finite
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T19:46:11.331804+00:00
-- url     : https://prove2.me/submissions/487959f7-2aef-459c-88bc-ba7aa774c051

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_80.hex_c6.Thm_Kyprianou_Ch10_Grey_bounded_reciprocal_truncations_bound_tail

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity inversePositiveMechanism)

namespace Kyprianou.Ch10.Round33

theorem grey_tail_for_quadratic_mechanism :
    ∀ (T : Mechanism.Parameters), T.killing = 0 →
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) →
      Kyprianou.Ch10.StageD.GreyAtInfinity T := by
  intro T hk hpsi
  have hc1 : Continuous (fun v : ℝ => Real.toNNReal v) := by
    first
    | exact continuous_toNNReal
    | fun_prop
  have hc3 : Continuous (fun θ : ℝ≥0 => Mechanism.psi T θ) := by
    have h : (fun θ : ℝ≥0 => Mechanism.psi T θ)
        = (fun θ : ℝ≥0 => (θ : ℝ)^2 / 2 - (θ : ℝ)) := by
      funext θ
      exact hpsi θ
    rw [h]
    fun_prop
  have hcont : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) := hc3.comp hc1
  have hpos : ∀ v ≥ 4, 0 < Mechanism.psi T (Real.toNNReal v) := by
    intro v hv
    have hv0 : (0:ℝ) ≤ v := by linarith
    rw [hpsi (Real.toNNReal v), Real.coe_toNNReal v hv0]
    nlinarith [sq_nonneg (v:ℝ), mul_pos (by linarith : (0:ℝ) < v) (by linarith : (0:ℝ) < v - 2)]
  have htrunc : ∀ b > 4, (∫ v in 4..b, (Mechanism.psi T (Real.toNNReal v))⁻¹) ≤ 1 := by
    intro b hb
    have hbound : ∀ v ∈ Set.Icc 4 b,
        1 / ((v:ℝ)^2 / 2 - (v:ℝ)) ≤ 4 / (v:ℝ)^2 := by
      intro v hv
      have hv4 : (4:ℝ) ≤ v := hv.1
      have hv0 : (0:ℝ) ≤ v := by linarith
      have hA : 0 < (v:ℝ)^2 / 2 - (v:ℝ) := by
        nlinarith [sq_nonneg (v:ℝ), mul_pos (by linarith : (0:ℝ) < v) (by linarith : (0:ℝ) < v - 2)]
      have hB : 0 < (v:ℝ)^2 / 4 := by nlinarith [sq_nonneg (v:ℝ)]
      have hprod : 0 ≤ (v:ℝ) * ((v:ℝ) - 4) := mul_nonneg (by linarith) (by linarith)
      have hle : (v:ℝ)^2 / 4 ≤ (v:ℝ)^2 / 2 - (v:ℝ) := by
        nlinarith [hprod]
      have hne : (v:ℝ) ≠ 0 := by linarith
      have hne2 : (v:ℝ)^2 ≠ 0 := by
        rw [pow_two]
        exact mul_ne_zero hne hne
      calc
        1 / ((v:ℝ)^2 / 2 - (v:ℝ)) ≤ 1 / ((v:ℝ)^2 / 4) :=
          one_div_le_one_div_of_le hB hle
        _ = 4 / (v:ℝ)^2 := by field_simp [hne2, ne_of_gt hB]
    have hpsi_eq (v : ℝ) (hv0 : 0 ≤ v) :
        (Mechanism.psi T (Real.toNNReal v))⁻¹ = 1 / ((v:ℝ)^2 / 2 - (v:ℝ)) := by
      rw [hpsi (Real.toNNReal v), Real.coe_toNNReal v hv0, inv_eq_one_div]
    have hconv : (∫ v in 4..b, (Mechanism.psi T (Real.toNNReal v))⁻¹)
        = (∫ v in 4..b, 1 / ((v:ℝ)^2 / 2 - (v:ℝ))) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith : (4:ℝ) ≤ b)]
      intro v hv
      have hv4 : (4:ℝ) ≤ v := hv.1
      have hv0 : (0:ℝ) ≤ v := by linarith
      exact hpsi_eq v hv0
    have hcphi : ContinuousOn (fun v : ℝ => 1 / ((v:ℝ)^2 / 2 - (v:ℝ))) (Set.Icc 4 b) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      intro v hv
      have hv4 : (4:ℝ) ≤ v := hv.1
      have hv0 : (0:ℝ) ≤ v := by linarith
      have hA : 0 < (v:ℝ)^2 / 2 - (v:ℝ) := by
        nlinarith [sq_nonneg (v:ℝ), mul_pos (by linarith : (0:ℝ) < v) (by linarith : (0:ℝ) < v - 2)]
      exact ne_of_gt hA
    have hcg : ContinuousOn (fun v : ℝ => 4 / (v:ℝ)^2) (Set.Icc 4 b) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      intro v hv
      have hv4 : (4:ℝ) ≤ v := hv.1
      have hv0 : (0:ℝ) ≤ v := by linarith
      have hne : (v:ℝ) ≠ 0 := by linarith
      have hne2 : (v:ℝ)^2 ≠ 0 := by
        rw [pow_two]
        exact mul_ne_zero hne hne
      exact hne2
    have hderiv : ∀ x ∈ uIcc 4 b,
        HasDerivAt (fun y : ℝ => -4 * (y:ℝ)⁻¹) (4 / (x:ℝ)^2) x := by
      intro x hx
      simp only [uIcc_of_le (by linarith : (4:ℝ) ≤ b)] at hx
      have hx4 : (4:ℝ) ≤ x := hx.1
      have hxne : (x:ℝ) ≠ 0 := by linarith
      have h1 : HasDerivAt (fun y : ℝ => (y:ℝ)⁻¹) (-1 / (x:ℝ)^2) x :=
        (hasDerivAt_id x).inv hxne
      have h2 := h1.const_mul (-4)
      rw [show (-4 * (-1 / (x:ℝ)^2)) = 4 / (x:ℝ)^2 by ring] at h2
      exact h2
    have hae : (fun v : ℝ => 1 / ((v:ℝ)^2 / 2 - (v:ℝ))) ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc 4 b)]
        (fun v : ℝ => 4 / (v:ℝ)^2) := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc 4 b))] with v hv
      exact hbound v ⟨hv.1, hv.2⟩
    have hmono : (∫ v in 4..b, 1 / ((v:ℝ)^2 / 2 - (v:ℝ)))
        ≤ (∫ v in 4..b, 4 / (v:ℝ)^2) := by
      refine intervalIntegral.integral_mono_ae_restrict (μ := volume) (a := 4) (b := b)
        (h := hae) (hab := ?_) (hf := ?_) (hg := ?_)
      · linarith
      · exact ContinuousOn.intervalIntegrable_of_Icc (by linarith) hcphi
      · exact ContinuousOn.intervalIntegrable_of_Icc (by linarith) hcg
    have hint : (∫ v in 4..b, 4 / (v:ℝ)^2) = 1 - 4 / b := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (ContinuousOn.intervalIntegrable_of_Icc (by linarith) hcg)
      rw [h]
      have hb0 : (0:ℝ) < b := by linarith
      field_simp
      ring
    rw [hconv]
    calc
      (∫ v in 4..b, 1 / ((v:ℝ)^2 / 2 - (v:ℝ))) ≤ (∫ v in 4..b, 4 / (v:ℝ)^2) := hmono
      _ = 1 - 4 / b := hint
      _ ≤ 1 := by
        have hb0 : (0:ℝ) < b := by linarith
        have hbpos : (0:ℝ) < 4 / b := by positivity
        linarith
  refine ⟨4, by norm_num, ?_⟩
  have htail : (∫⁻ v in Ici 4,
      inversePositiveMechanism T (Real.toNNReal v)
      ∂(volume : Measure ℝ))
      ≤ ENNReal.ofReal 1 := by
    have h := Kyprianou.Ch10.Grey.bounded_reciprocal_truncations_bound_tail (a := 4) (B := 1)
      T hcont hpos htrunc
    simpa using h
  exact lt_of_le_of_lt htail (by simp)

end Kyprianou.Ch10.Round33

theorem solution :
    ∀ (T : Mechanism.Parameters), T.killing = 0 →
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) →
      Kyprianou.Ch10.StageD.GreyAtInfinity T := by
  exact Kyprianou.Ch10.Round33.grey_tail_for_quadratic_mechanism
