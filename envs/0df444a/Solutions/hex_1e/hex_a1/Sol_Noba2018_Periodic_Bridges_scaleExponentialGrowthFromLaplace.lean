-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scaleExponentialGrowthFromLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:26.85449+00:00
-- url     : https://prove2.me/submissions/dda61828-fb85-457a-922e-f8764fc04813

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (s : ℝ) (hs : 0 < s)
    (hN : ∀ z ≥ 0, 0 ≤ W z) (hMono : MonotoneOn W (Ici 0))
    (hInt : IntegrableOn (fun z : ℝ => Real.exp (-s*z)*W z) (Ioi 0)) :
    ∀ x ≥ 0, W x ≤
      ((∫ z in Ioi (0 : ℝ), Real.exp (-s*z)*W z)*Real.exp s)*Real.exp (s*x) := by
  intro x hx
  let f (z : ℝ) := Real.exp (-s*z)*W z
  let c := Real.exp (-s*(x+1))*W x
  have hsub : Ioo x (x+1) ⊆ Ioi 0 := fun _ hz => hx.trans_lt hz.1
  have hc : c ≤ ∫ z in Ioo x (x+1), f z := by
    have h := setIntegral_mono_on (integrable_const c) (hInt.mono_set hsub)
      measurableSet_Ioo (fun z hz => ?_)
    · rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
        add_sub_cancel_left, one_mul] at h
    · have hz0 : 0 ≤ z := le_of_lt (show 0 < z from hsub hz)
      have hW : W x ≤ W z := hMono (mem_Ici.mpr hx) (mem_Ici.mpr hz0) hz.1.le
      have hE : Real.exp (-s*(x+1)) ≤ Real.exp (-s*z) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz.2.le (neg_nonpos.mpr hs.le))
      exact mul_le_mul hE hW (hN x hx) (Real.exp_nonneg _)
  have hfN : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact mul_nonneg (Real.exp_nonneg _) (hN z (show 0 < z from hz).le)
  have h := hc.trans (setIntegral_mono_set hInt hfN (ae_of_all _ hsub))
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (s*(x+1)))
  change Real.exp (s*(x+1))*(Real.exp (-s*(x+1))*W x) ≤ _ at hm
  rw [← mul_assoc, ← Real.exp_add, show s*(x+1)+ -s*(x+1) = 0 by ring,
    Real.exp_zero,one_mul] at hm
  refine hm.trans_eq ?_
  rw [show s*(x+1) = s*x+s by ring,Real.exp_add]
  ring
