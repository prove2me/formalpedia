-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4RationalBellmanAction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:19:54.783277+00:00
-- url     : https://prove2.me/submissions/28296814-39c2-489a-a5f1-1c8993778a8c

import Theorems.hex_85.hex_49.Thm_Renaud2019_Parisian_Bridges_rationalActionSuffices
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A monotone continuation value allows replacement of all feasible real
dividends by a countable dense set. Approximation from below preserves
funding and increases the post-payment reserve. -/
theorem solution (C : ℝ → ℝ≥0∞) (hC : Monotone C) (hCm : Measurable C) :
    let V (x : ℝ) := ⨆ d : ℚ, if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x then
      ENNReal.ofReal (d:ℝ) + C (x-(d:ℝ)) else 0
    Measurable V ∧ Monotone V ∧
    ∀ x : ℝ, V x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d) := by
  classical
  dsimp only
  let V (x : ℝ) := ⨆ d : ℚ, if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x then
    ENNReal.ofReal (d:ℝ) + C (x-(d:ℝ)) else 0
  refine ⟨?_,?_,?_⟩
  · apply Measurable.iSup
    intro d
    have H : MeasurableSet {x : ℝ | 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x} :=
      (show MeasurableSet {x : ℝ | 0 ≤ (d:ℝ)} by by_cases h : 0 ≤ (d:ℝ) <;> simp [h]).inter
        (measurableSet_le measurable_const (measurable_const.max measurable_id))
    exact Measurable.ite H (measurable_const.add (hCm.comp (measurable_id.sub_const _))) measurable_const
  · intro x z hx
    apply iSup_le
    intro d
    by_cases h : 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x
    · have h' : 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 z :=
        ⟨h.1,h.2.trans (max_le_max le_rfl hx)⟩
      rw [if_pos h]
      exact le_iSup_of_le d (by rw [if_pos h']; exact add_le_add_right (hC (sub_le_sub_right hx _)) _)
    · rw [if_neg h]; exact zero_le
  · intro x
    change V x = _
    have hIf : V x = ⨆ (d : ℚ) (_ : 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x),
        ENNReal.ofReal (d:ℝ) + C (x-(d:ℝ)) := by
      apply le_antisymm
      · apply iSup_le
        intro d
        by_cases h : 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x
        · rw [if_pos h]
          exact le_iSup_of_le d (le_iSup_of_le h le_rfl)
        · rw [if_neg h]; exact zero_le
      · apply iSup_le
        intro d
        apply iSup_le
        intro hd
        exact le_iSup_of_le d (by rw [if_pos hd])
    exact hIf.trans
      (Renaud2019.Parisian.Bridges.rationalActionSuffices C hC x (max 0 x) (le_max_left _ _)).symm
