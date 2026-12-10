-- Prove2me | solution 1 for Mata2024.Bridges.smoothnessAdapter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:27:52.488941+00:00
-- url     : https://prove2.me/submissions/abd63531-9b14-47e5-8013-62386c73c346

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f d e : ℝ → ℝ) (hf : Cline1 f d) :
    let d' := (Ioi (0:ℝ)).piecewise d (fun _ => 0)
    Noba2021.Cline1 f d' ∧ EqOn d' d (Ioi 0) ∧
      (Cline2 f d e → Noba2021.Cline2 f d' e) := by
  let d' := (Ioi (0:ℝ)).piecewise d (fun _ => 0)
  have hEq : EqOn d' d (Ioi 0) := fun x hx => Set.piecewise_eq_of_mem (Ioi (0:ℝ)) d (fun _ => 0) hx
  have hM : Measurable d' := hf.2.1.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hC : ContinuousOn d' (Ioi 0) := hf.2.1.congr hEq
  have hb : ∀ x > 0, HasDerivAt f (d' x) x := by
    intro x hx
    rw [hEq hx]
    exact hf.2.2.1 x hx
  have hLoc : Noba2021.LocBound d' (Ioi 0) := by
    intro x hx
    have H := (Metric.continuousWithinAt_iff.mp (hC x hx)) 1 zero_lt_one
    obtain ⟨ε,hε,hD⟩ := H
    refine ⟨ε,|d' x|+1,hε,?_⟩
    intro y hy
    have hdist : dist y x < ε := by
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
    have hB := hD hy.1 hdist
    rw [Real.dist_eq] at hB
    linarith [abs_sub_abs_le_abs_sub (d' y) (d' x)]
  have hFD : Noba2021.DensityOn f d' (Ioi 0) := by
    refine ⟨hM,hLoc,?_⟩
    intro a ha b hb' hab
    have hSub : uIcc a b ⊆ Ioi (0:ℝ) := by
      rw [uIcc_of_le hab]
      exact fun _ hx => (mem_Ioi.mp ha).trans_le hx.1
    have hi : IntervalIntegrable d' volume a b := (hC.mono hSub).intervalIntegrable
    exact ⟨hi,(intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hb x (hSub hx)) hi).symm⟩
  have hN : Noba2021.Cline1 f d' := ⟨hf.1,hFD,hf.2.2.2⟩
  refine ⟨hN,hEq,?_⟩
  intro H
  refine ⟨hN,hC,hb,H.2.2.2.1.1,H.2.2.2.1.2.1,?_⟩
  intro x hx y hy hxy
  change IntervalIntegrable e volume x y ∧ d' y - d' x = ∫ u in x..y, e u
  rw [hEq hx,hEq hy]
  exact H.2.2.2.1.2.2 x hx y hy hxy
