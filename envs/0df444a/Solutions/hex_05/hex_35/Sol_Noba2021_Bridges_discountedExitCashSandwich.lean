-- Prove2me | solution 1 for Noba2021.Bridges.discountedExitCashSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:55:57.313259+00:00
-- url     : https://prove2.me/submissions/5fb8b43e-129e-4dfa-86d1-e928b2f3ac46

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2f.hex_ca.Thm_Noba2021_Bridges_discountedCashCutoff
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q)
    (e : ℝ) (he : 0 ≤ e) (hbd : ∀ t, A t ≤ e)
    (U₁ D₁ U₂ D₂ : WithTop ℝ≥0)
    (hL : ∀ s : ℝ≥0, U₁ = (s:WithTop ℝ≥0) → U₁ < D₁ → A s = e)
    (hU : ∀ s : ℝ≥0, U₂ = (s:WithTop ℝ≥0) → U₂ < D₂ → ∀ t < s, A t = 0)
    (hZ : ¬ U₂ < D₂ → ∀ t, A t = 0) :
    ENNReal.ofReal (e*(if U₁ < D₁ then disc q U₁ else 0)) ≤ discountedIntegral q A ∧
    discountedIntegral q A ≤ ENNReal.ofReal (e*(if U₂ < D₂ then disc q U₂ else 0)) := by
  have hedisc (s : ℝ≥0) :
      ENNReal.ofReal (e*disc q (s:WithTop ℝ≥0)) =
        ENNReal.ofReal (Real.exp (-q*(s:ℝ))) * ENNReal.ofReal e := by
    simp only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    rw [ENNReal.ofReal_mul he,mul_comm]
  have witness (u : WithTop ℝ≥0) (hn : u ≠ ⊤) : ∃ t : ℝ≥0, u = (t:WithTop ℝ≥0) := by
    cases u with
    | top => exact (hn rfl).elim
    | coe t => exact ⟨t,rfl⟩
  constructor
  · by_cases h : U₁ < D₁
    · obtain ⟨s,hs⟩ := witness U₁ h.ne_top
      rw [if_pos h,hs,hedisc]
      have hh := (Noba2021.Bridges.discountedCashCutoff A hm h0 hr q hq s e hbd).1
      rwa [hL s hs h] at hh
    · simp [h]
  · by_cases h : U₂ < D₂
    · obtain ⟨s,hs⟩ := witness U₂ h.ne_top
      rw [if_pos h,hs,hedisc]
      exact (Noba2021.Bridges.discountedCashCutoff A hm h0 hr q hq s e hbd).2 (hU s hs h)
    · simp only [if_neg h,mul_zero,ENNReal.ofReal_zero]
      have hz := hZ h
      have hh := (Noba2021.Bridges.discountedCashCutoff A hm h0 hr q hq 0 0
        (fun t => (hz t).le)).2 (fun t _ => hz t)
      simpa only [ENNReal.ofReal_zero,mul_zero] using hh
