-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.zeroLeftDerivOfVanishingSlopeBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:40:43.559859+00:00
-- url     : https://prove2.me/submissions/244e2ef3-23d4-4aa8-aae4-098f2f6adf6e

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (F H : ℝ → ℝ)
    (hF : ∀ t ≤ 0, F t = 0)
    (hH : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 0))
    (hB : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |F t| ≤ t*H t) :
    HasDerivAt F 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  have h0 := hF 0 le_rfl
  constructor
  · have he : slope F 0 =ᶠ[𝓝[<] (0:ℝ)] (fun _ => (0:ℝ)) := by
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Iio 0)] with t ht
      rw [slope_def_field,hF t (show t < 0 from ht).le,h0,sub_self,zero_div]
    exact tendsto_const_nhds.congr' he.symm
  · rw [Metric.tendsto_nhds] at hH ⊢
    intro ε hε
    filter_upwards [hH ε hε,hB,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht hBt ht0
    have hp : 0 < t := ht0
    have hle : |F t/t| ≤ H t := by
      rw [abs_div,abs_of_pos hp]
      exact (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hBt)
    simp only [slope_def_field,h0,sub_zero,Real.dist_eq]
    exact hle.trans_lt ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using ht))
