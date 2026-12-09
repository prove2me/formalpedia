-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.boundedPrimitiveOfCompactTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:05:28.069312+00:00
-- url     : https://prove2.me/submissions/fbe77c7d-1699-4b5c-bc2e-5daef8a9b33b

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

open MeasureTheory Set intervalIntegral Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (hg : Continuous g) (hi : Integrable g volume)
    (M : ℝ) (hM : 0 ≤ M) (hGb : ∀ x, ‖g x‖ ≤ M) :
    let F (x : ℝ) := ∫ u in (0:ℝ)..x,g u
    (∀ x, HasDerivAt F (g x) x) ∧ Continuous F ∧ LipschitzWith M.toNNReal F ∧
    (∀ x, ‖F x‖ ≤ ∫ u, ‖g u‖) ∧
    (ContDiff ℝ 1 g → ContDiff ℝ 2 F) := by
  dsimp only
  let F (x : ℝ) := ∫ u in (0:ℝ)..x,g u
  have hD (x : ℝ) : HasDerivAt F (g x) x := (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFd : deriv F = g := funext (fun x => (hD x).deriv)
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  refine ⟨hD,hc,?_,?_,?_⟩
  · rw [lipschitzWith_iff_dist_le_mul,Real.coe_toNNReal _ hM]
    intro x y
    simp only [Real.dist_eq, ← Real.norm_eq_abs]
    change ‖(∫ u in (0:ℝ)..x,g u)-(∫ u in (0:ℝ)..y,g u)‖ ≤ _
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := y) (b := x) (fun u _ => hGb u))
  · intro x
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_le_integral hi.norm (Eventually.of_forall (fun _ => norm_nonneg _))
  · intro h
    change ContDiff ℝ ((1:WithTop ℕ∞)+1) F
    exact (contDiff_succ_iff_deriv).2 ⟨fun x => (hD x).differentiableAt,by intro H; norm_num at H,by rw [hFd]; exact h⟩
