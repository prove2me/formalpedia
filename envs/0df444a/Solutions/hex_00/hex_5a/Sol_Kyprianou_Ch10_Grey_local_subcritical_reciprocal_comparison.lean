-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.local_subcritical_reciprocal_comparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:22:59.394766+00:00
-- url     : https://prove2.me/submissions/1d2a7496-41b9-4f52-a5ef-1f834c20dc95

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ) :
    ∃ ε : Time, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < (ε : ℝ) →
      let ψ := Mechanism.psi T s.toNNReal
      let d := (ψ - ρ*s)/s^2
      let R := 1/(ρ*s) - 1/ψ
      0 ≤ d ∧ d/(2*ρ^2) ≤ R ∧ R ≤ d/ρ^2 := by
  let p : Time → ℝ := fun q => Mechanism.psi T q / (q : ℝ)
  have hz : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hP : Tendsto p (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ) := by
    apply EReal.tendsto_coe.mp
    simpa only [p,HasRightSlope,hz,sub_zero,EReal.coe_zero,EReal.coe_div] using hρ
  have hbound : ∀ᶠ q : Time in nhdsWithin 0 (Ioi 0), p q < 2*ρ :=
    hP.eventually (Iio_mem_nhds (show ρ < 2*ρ by linarith))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hbound
  refine ⟨δ.toNNReal,Real.toNNReal_pos.mpr hδ,?_⟩
  intro s hs htop
  let q := s.toNNReal
  have hq : 0 < q := Real.toNNReal_pos.mpr hs
  have hqR : (q : ℝ) = s := Real.coe_toNNReal _ hs.le
  have hlt : p q < 2*ρ := by
    apply hBall
    refine ⟨?_,hq⟩
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, hqR, sub_zero, abs_of_pos hs]
    simpa [Real.coe_toNNReal _ hδ.le] using htop
  have hUpper : Mechanism.psi T q < 2*ρ*s := by
    apply (div_lt_iff₀ hs).mp
    simpa [p,hqR] using hlt
  have hLower : ρ*s ≤ Mechanism.psi T q := by
    have hConv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
    have hF : ∀ᶠ r : Time in nhdsWithin 0 (Ioi 0), p r ≤ p q := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hq)] with r hr hrq
      have hrR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
      have hrqR : (r : ℝ) < s := by exact hqR ▸ (show (r : ℝ) < (q : ℝ) by exact_mod_cast hrq)
      have H := hConv.secant_mono_aux1 (x := (0 : ℝ)) (y := (r : ℝ)) (z := s)
        (by simp) hs.le hrR hrqR
      simp only [Real.toNNReal_zero,Real.toNNReal_coe,hz,sub_zero,mul_zero,zero_add] at H
      dsimp [p]
      rw [hqR]
      exact (div_le_div_iff₀ hrR hs).mpr (by simpa [q,mul_comm] using H)
    have H := le_of_tendsto hP hF
    exact (le_div_iff₀ hs).mp (by simpa [p,hqR] using H)
  dsimp
  change 0 ≤ (Mechanism.psi T q - ρ*s)/s^2 ∧ _ ∧ _
  have hPos : 0 < Mechanism.psi T q := (mul_pos hp hs).trans_le hLower
  have hD : 0 ≤ (Mechanism.psi T q - ρ*s)/s^2 :=
    div_nonneg (sub_nonneg.mpr hLower) (sq_nonneg s)
  have hR : 1/(ρ*s) - 1/Mechanism.psi T q =
      ((Mechanism.psi T q - ρ*s)/s^2) / (ρ*(Mechanism.psi T q/s)) := by
    field_simp [hp.ne', hs.ne', hPos.ne']
    <;> ring
  change 0 ≤ (Mechanism.psi T q - ρ*s)/s^2 ∧
    ((Mechanism.psi T q - ρ*s)/s^2)/(2*ρ^2) ≤ 1/(ρ*s) - 1/Mechanism.psi T q ∧
    1/(ρ*s) - 1/Mechanism.psi T q ≤ ((Mechanism.psi T q - ρ*s)/s^2)/ρ^2
  have hL' : ρ ≤ Mechanism.psi T q / s := (le_div_iff₀ hs).mpr hLower
  have hU' : Mechanism.psi T q / s ≤ 2*ρ := (div_le_iff₀ hs).mpr hUpper.le
  rw [hR]
  refine ⟨hD, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left hD (mul_pos hp (div_pos hPos hs))
    calc
      ρ * (Mechanism.psi T q / s) ≤ ρ * (2*ρ) := mul_le_mul_of_nonneg_left hU' hp.le
      _ = 2*ρ^2 := by ring
  · apply div_le_div_of_nonneg_left hD (sq_pos_of_pos hp)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hL' hp.le
