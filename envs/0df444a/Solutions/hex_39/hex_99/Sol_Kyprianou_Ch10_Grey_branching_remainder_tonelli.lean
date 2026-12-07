-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_remainder_tonelli
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:52:26.199358+00:00
-- url     : https://prove2.me/submissions/196fd89a-f2ee-4c26-afc7-3118e5d09891

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_3b.hex_33.Thm_Kyprianou_Ch10_Grey_branching_remainder_compensated
import Theorems.hex_9a.hex_fa.Thm_Kyprianou_Ch10_Grey_branching_jump_measure_sigma_finite
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) :
    (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s) / s^2) ∂volume) =
      ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) +
        ∫⁻ z : Time, ∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal ((Real.exp (-(s*(z : ℝ))) - 1 + s*(z : ℝ)) / s^2) ∂volume ∂T.jumps := by
  letI := Kyprianou.Ch10.Grey.branching_jump_measure_sigma_finite T
  let V := (volume : Measure ℝ).restrict (Ioc 0 (θ : ℝ))
  let g : ℝ → Time → Mass := fun s z =>
    ENNReal.ofReal ((Real.exp (-(s*(z : ℝ))) - 1 + s*(z : ℝ)) / s^2)
  let c := ENNReal.ofReal ((T.gaussianVariance : ℝ)/2)
  have hg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    fun_prop
  have hPoint (s : ℝ) (hs : 0 < s) :
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s) / s^2) =
        c + ∫⁻ z, g s z ∂T.jumps := by
    obtain ⟨hF,hf,_⟩ := Kyprianou.Ch10.Grey.branching_remainder_compensated T hk hM ρ hr s.toNNReal
    simp only [Real.coe_toNNReal _ hs.le] at hf hF
    let f : Time → ℝ := fun z => Real.exp (-(s*(z : ℝ))) - 1 + s*(z : ℝ)
    have hf0 (z : Time) : 0 ≤ f z := by dsimp [f]; linarith [Real.add_one_le_exp (-(s*(z : ℝ)))]
    have hs2 : 0 < s^2 := sq_pos_of_pos hs
    have hI : (∫ z, f z ∂ T.jumps) / s^2 = ∫ z, f z / s^2 ∂T.jumps :=
      (integral_div _ _).symm
    rw [hf,add_div]
    have hG : (T.gaussianVariance : ℝ)*s^2/2/s^2 = (T.gaussianVariance : ℝ)/2 := by
      field_simp [hs.ne']
    rw [hG,ENNReal.ofReal_add (by positivity) (div_nonneg (integral_nonneg hf0) hs2.le),hI]
    rw [ofReal_integral_eq_lintegral_ofReal (hF.div_const _)
      (Eventually.of_forall fun z => div_nonneg (hf0 z) hs2.le)]
  calc
    _ = ∫⁻ s, (c + ∫⁻ z, g s z ∂T.jumps) ∂V := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) (θ : ℝ)) measurableSet_Ioc] with s hs
      exact hPoint s hs.1
    _ = (∫⁻ _ : ℝ, c ∂V) + ∫⁻ z, ∫⁻ s, g s z ∂V ∂T.jumps := by
      rw [lintegral_add_left measurable_const,lintegral_lintegral_swap (μ := V) (ν := T.jumps) hg.aemeasurable]
    _ = _ := by
      rw [lintegral_const]
      have hV : V univ = ENNReal.ofReal (θ : ℝ) := by
        simp [V,Measure.restrict_apply_univ,Real.volume_Ioc]
      rw [hV,← ENNReal.ofReal_mul (show 0 ≤ (T.gaussianVariance : ℝ)/2 by positivity)]
      congr 2
      ring
