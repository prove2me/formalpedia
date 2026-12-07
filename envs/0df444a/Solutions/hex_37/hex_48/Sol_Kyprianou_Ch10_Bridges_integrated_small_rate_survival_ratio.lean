-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.integrated_small_rate_survival_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:29:57.474901+00:00
-- url     : https://prove2.me/submissions/8af1be73-524e-4f4e-bfdf-bef19d325769

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10

private noncomputable def E (r z : Time) : ℝ :=
  (1 - Real.exp (-((r : ℝ) * (z : ℝ))))/(r : ℝ)

/-- The small-rate ratio of survival factors converges in the integral.
The dominating function is linear in the actual stopped observation. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) P)
    (x : Time) (hx : 0 < x) :
    Tendsto (fun r : Time => ∫ w,
      (1 - Real.exp (-((r : ℝ) * (Z w : ℝ)))) /
      (1 - Real.exp (-((r : ℝ) * (x : ℝ)))) ∂P)
      (nhdsWithin (0 : Time) (Ioi 0))
      (nhds (∫ w, (Z w : ℝ)/(x : ℝ) ∂P)) := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hlim (z : Time) : Tendsto (fun r => E r z)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (z : ℝ)) :=
    (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).2.2
  have hden : ∀ᶠ r : Time in nhdsWithin (0 : Time) (Ioi 0), (x : ℝ)/2 < E r x :=
    (hlim x).eventually (lt_mem_nhds (by linarith))
  have hm : Tendsto (fun r : Time => ∫ w, E r (Z w) / E r x ∂P)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (∫ w, (Z w : ℝ)/(x : ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => (Z w : ℝ)/((x : ℝ)/2))
    · apply Eventually.of_forall
      intro r
      apply Measurable.aestronglyMeasurable
      unfold E
      fun_prop
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0),hden] with r hr hrx
      apply Eventually.of_forall
      intro w
      have hE := (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero (Z w)).2.1 r hr
      have hepos : 0 < E r x := (half_pos hx').trans hrx
      change 0 ≤ E r (Z w) ∧ E r (Z w) ≤ (Z w : ℝ) at hE
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hE.1 hepos.le)]
      exact (div_le_div_of_nonneg_right hE.2 hepos.le).trans
        (div_le_div_of_nonneg_left (Z w).coe_nonneg (half_pos hx') hrx.le)
    · exact hI.div_const _
    · exact Eventually.of_forall fun w => (hlim (Z w)).div (hlim x) hx'.ne'
  apply hm.congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with r hr
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from ne_of_gt hr)
  simp only [E, div_div_div_cancel_right₀ hr']
