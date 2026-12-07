-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.nonnegative_right_slope_is_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:41.705803+00:00
-- url     : https://prove2.me/submissions/83891c9f-b3ef-4558-ab57-3e43942891a6

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (s : EReal) (hs : HasRightSlope (Mechanism.psi T) s) (hn : 0 ≤ s) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (ρ : EReal) = s ∧
      Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ))
        (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ) := by
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hcv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hS : Tendsto (fun θ : Time => ((Mechanism.psi T θ / (θ : ℝ) : ℝ) : EReal))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds s) := by
    simpa only [HasRightSlope,h0,EReal.coe_zero,sub_zero,EReal.coe_div] using hs
  have hBound : ∀ᶠ θ : Time in nhdsWithin (0 : Time) (Ioi 0),
      ((Mechanism.psi T θ / (θ : ℝ) : ℝ) : EReal) ≤ (Mechanism.psi T 1 : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : Time) < 1 from zero_lt_one)] with θ hθ
    have hθ0 : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ.1
    have hθ1 : (θ : ℝ) < 1 := by exact_mod_cast hθ.2
    have hh := hcv.secant_mono_aux2 (x := (0 : ℝ)) (y := (θ : ℝ)) (z := (1 : ℝ))
      (by simp) (by simp) hθ0 hθ1
    simp only [Real.toNNReal_coe,Real.toNNReal_zero,Real.toNNReal_one,h0,sub_zero,div_one] at hh
    exact_mod_cast hh
  have htop : s ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (le_of_tendsto hS hBound)
  have hbot : s ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (0 : ℝ)) hn
  have hR : (s.toReal : EReal) = s := EReal.coe_toReal htop hbot
  rw [← hR] at hn
  refine ⟨s.toReal,by exact_mod_cast hn,hR,?_⟩
  rw [← hR] at hS
  exact EReal.tendsto_coe.mp hS
