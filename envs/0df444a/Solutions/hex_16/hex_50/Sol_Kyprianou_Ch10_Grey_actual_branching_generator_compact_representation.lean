-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_branching_generator_compact_representation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:45:33.945748+00:00
-- url     : https://prove2.me/submissions/ffc21899-a7bb-4c28-86a3-1fd02452e7b3

import Theorems.hex_3b.hex_a9.Thm_Kyprianou_Ch10_Grey_compact_laplace_representation_excludes_infinite_atom
import Theorems.hex_a6.hex_be.Thm_Kyprianou_Ch10_Grey_compact_weighted_laplace_cluster_representation
import Theorems.hex_d2.hex_a9.Thm_Kyprianou_Ch10_Grey_small_time_affine_laplace_generator_limit
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → Time → Time) (hu : HasCumulant Y u)
    (ψ : ℝ → ℝ) (h0 : ∀ q : Time, u 0 q = q)
    (hD : ∀ q : Time, HasDerivWithinAt (fun h : ℝ => (u h.toNNReal q : ℝ))
      (-ψ q) (Ici 0) 0)
    (hψ : ContinuousWithinAt ψ (Ioi 0) 0) :
    ∃ M : FiniteMeasure Mass, (M : Measure Mass) {⊤} = 0 ∧
      ∀ q : Time, 0 < q →
      (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
        ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1) := by
  let h (n : ℕ) : ℝ := 1/(n+1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hh : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hp⟩
  let b (n : ℕ) : Time := (h n).toNNReal
  let μ (n : ℕ) : Measure Mass := transition Y (b n) ((b n)^2)
  haveI inst (n : ℕ) : IsProbabilityMeasure (μ n) := by
    letI := Y.probability ((b n)^2)
    exact Measure.isProbabilityMeasure_map (Y.measurable_coordinate _).aemeasurable
  let c (n : ℕ) : Mass := ENNReal.ofReal ((h n * (h n)^2)⁻¹)
  have hLap (n : ℕ) (q : Time) :
      (∫ z, (expNegMass q z).toReal ∂μ n) =
        Real.exp (-((h n)^2 * (u (b n) q : ℝ))) := by
    have hm : Measurable (expNegMass q) := by
      unfold expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    have hF : ∀ z, expNegMass q z < ⊤ := by intro z; unfold expNegMass; split <;> simp
    rw [integral_toReal hm.aemeasurable (Eventually.of_forall hF)]
    have he : (∫⁻ z, expNegMass q z ∂μ n) =
        laplace Y ((b n)^2) (b n) q :=
      lintegral_map hm (Y.measurable_coordinate _)
    rw [he, hu]
    simp only [expNegMass, ENNReal.coe_ne_top, if_false, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.coe_toReal, NNReal.coe_pow, b, Real.coe_toNNReal _ (hp n).le, mul_comm]
  have hA (q : Time) : Tendsto (fun n => (h n)⁻¹ * (q:ℝ) +
    (c n).toReal * ((∫ z, (expNegMass q z).toReal ∂μ n) - 1)) atTop (𝓝 (ψ q)) := by
    have hInit : (u ((0:ℝ).toNNReal) q : ℝ) = q := by simp [h0]
    have hJ := (Kyprianou.Ch10.Grey.small_time_affine_laplace_generator_limit (fun s : ℝ => (u s.toNNReal q : ℝ))
      q (ψ q) hInit (hD q)).comp hh
    apply hJ.congr
    intro n
    change (q:ℝ)/(h n) + (Real.exp (-((h n)^2 * (u (b n) q:ℝ))) - 1)/(h n*(h n)^2) = _
    rw [hLap, show (c n).toReal = (h n * (h n)^2)⁻¹ from
      ENNReal.toReal_ofReal (by positivity)]
    simp only [div_eq_mul_inv]
    ring
  obtain ⟨M,hM⟩ := Kyprianou.Ch10.Grey.compact_weighted_laplace_cluster_representation μ c
      (fun _ => ENNReal.ofReal_ne_top) (fun n => (h n)⁻¹) (fun q => ψ q) hA
  refine ⟨M, ?_, hM⟩
  apply Kyprianou.Ch10.Grey.compact_laplace_representation_excludes_infinite_atom (M : Measure Mass) ψ hψ
  intro q hq
  simpa only [Real.coe_toNNReal _ hq.le, NNReal.coe_zero, NNReal.coe_one] using
    hM q.toNNReal (Real.toNNReal_pos.mpr hq)
