-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.antitoneEqOnPositiveOfAeEqContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:53:49.616221+00:00
-- url     : https://prove2.me/submissions/0957aee5-f962-4bfe-80f0-2dfd3ef646fa

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (κ H : ℝ → ℝ) (hκ : AntitoneOn κ (Ioi (0 : ℝ)))
    (hH : ContinuousOn H (Ioi (0 : ℝ)))
    (hEq : κ =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] H) :
    EqOn κ H (Ioi (0 : ℝ)) := by
  have hex (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
      ∃ y ∈ Ioo a b, κ y = H y := by
    let μ := (volume : Measure ℝ).restrict (Ioo a b)
    have hμ : μ univ ≠ 0 := by
      change volume.restrict (Ioo a b) univ ≠ 0
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have _ : NeZero μ := ⟨fun h0 => hμ (by simp [h0])⟩
    have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun y hy => ha.trans_lt hy.1
    have hEq' : κ =ᵐ[μ] H := ae_restrict_of_ae_restrict_of_subset hsub hEq
    exact ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).and hEq').exists
  intro x hx
  have hx' : 0 < x := hx
  rcases lt_trichotomy (κ x) (H x) with hlo | heq | hhi
  · exfalso
    let ε := (H x - κ x) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.1 (hH x hx) ε hε
    obtain ⟨y, hy, hEqy⟩ := hex x (x+δ) hx'.le (lt_add_of_pos_right x hδ)
    have hy0 : 0 < y := hx'.trans hy.1
    have hd : dist y x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hnear' := hnear (show y ∈ Ioi (0 : ℝ) from hy0) hd
    rw [Real.dist_eq, abs_lt] at hnear'
    have hlo' := hκ hx (show y ∈ Ioi (0 : ℝ) from hy0) hy.1.le
    rw [hEqy] at hlo'
    dsimp [ε] at hnear'
    linarith [hnear'.1]
  · exact heq
  · exfalso
    let ε := (κ x - H x) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.1 (hH x hx) ε hε
    let a := max 0 (x-δ)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hax : a < x := max_lt hx' (sub_lt_self x hδ)
    obtain ⟨y, hy, hEqy⟩ := hex a x ha0 hax
    have hy0 : 0 < y := ha0.trans_lt hy.1
    have hd : dist y x < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
      have hl := (le_max_right 0 (x-δ)).trans_lt hy.1
      linarith
    have hnear' := hnear (show y ∈ Ioi (0 : ℝ) from hy0) hd
    rw [Real.dist_eq, abs_lt] at hnear'
    have hhi' := hκ (show y ∈ Ioi (0 : ℝ) from hy0) hx hy.2.le
    rw [hEqy] at hhi'
    dsimp [ε] at hnear'
    linarith [hnear'.2]


