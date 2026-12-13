-- Prove2me | solution 1 for KLP2012.Bridges.completelyMonotoneMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:31:34.344856+00:00
-- url     : https://prove2.me/submissions/d59f4e7d-eadf-4881-8f06-4cd7f304074c

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
open MeasureTheory Set Filter KLP2012
open scoped Topology
noncomputable section

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] :
    CompletelyMonotone (fun x : ℝ => ∫ t in Ioi (0:ℝ), Real.exp (-x*t) ∂μ) := by
  let f (x : ℝ) := ∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ
  have hf : ∀ x>0,-f x=(0:ℝ)*Real.exp (0*x)-∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ :=
    fun x _=>by simp [f]
  have hC := Noba2018.Periodic.laplaceMixtureAnalytic μ 0 0 (fun x=>-f x) hf
  have hC' : ContDiffOn ℝ ⊤ f (Ioi 0) := by
    have hh := hC.neg
    simpa only [neg_neg] using hh
  refine ⟨hC',?_⟩
  intro n x hx
  have H := (Noba2018.Periodic.laplaceMixtureCurve μ 0 0 (fun x=>-f x) hf).1 n x hx
  change iteratedDeriv n (-f) x=0*0^n*Real.exp (0*x)-(-1:ℝ)^n*(∫ t in Ioi (0:ℝ), t^n*Real.exp (-x*t) ∂μ) at H
  simp only [iteratedDeriv_neg,zero_mul,zero_sub,neg_inj] at H
  change 0≤(-1:ℝ)^n*iteratedDeriv n f x
  rw [H,← mul_assoc,← pow_add,show n+n=2*n by omega,pow_mul]
  norm_num
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := μ)] with t ht
  exact mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
