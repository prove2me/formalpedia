-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionPositiveBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:51:57.718704+00:00
-- url     : https://prove2.me/submissions/72681bb1-c8b9-4e81-9553-82fa4563a610

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem solution (A ρ : ℝ → ℝ) (s M : ℝ) (hs : 0 < s) (hM : 0 ≤ M)
    (hA : MonotoneOn A (Ici 0)) (hAp : ∀ t ≥ 0, 0 ≤ A t)
    (hρ : ∀ t ∈ Ioo (0:ℝ) s, 0 ≤ ρ t ∧ ρ t ≤ M)
    (hI : IntegrableOn (fun u => ρ u*A (s-u)) (Ioo 0 s)) :
    |∫ u in Ioo (0:ℝ) s, ρ u*A (s-u)| ≤ s*(M*A s) := by
  have hn : 0 ≤ ∫ u in Ioo (0:ℝ) s, ρ u*A (s-u) :=
    setIntegral_nonneg measurableSet_Ioo (fun u hu => mul_nonneg (hρ u hu).1
      (hAp _ (sub_nonneg.mpr (show u < s from hu.2).le)))
  rw [abs_of_nonneg hn]
  have hC : IntegrableOn (fun _ : ℝ => M*A s) (Ioo 0 s) := integrableOn_const (by simp)
  have he := setIntegral_mono_on hI hC measurableSet_Ioo (fun u hu => by
    have hu0 : 0 ≤ s-u := sub_nonneg.mpr hu.2.le
    exact mul_le_mul (hρ u hu).2 (hA (mem_Ici.mpr hu0) (mem_Ici.mpr hs.le)
      (sub_le_self _ hu.1.le)) (hAp _ hu0) hM)
  rw [setIntegral_const,measureReal_def,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal hs.le,smul_eq_mul] at he
  exact he
