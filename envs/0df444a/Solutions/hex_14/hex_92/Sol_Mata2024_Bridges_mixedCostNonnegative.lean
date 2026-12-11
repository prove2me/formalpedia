-- Prove2me | solution 1 for Mata2024.Bridges.mixedCostNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:47:44.082439+00:00
-- url     : https://prove2.me/submissions/594b0cb1-bbcc-4cd6-9633-98d3d8396c63

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_28.hex_59.Thm_Mata2024_Bridges_leftSlopeFromLeft
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (α r β : ℝ) (hr : 0 < r) (w : ℝ→ℝ) (hw : Payoff w α r β)
    (p : ℝ) (hp : p∈Icc 0 1) :
    ∀ y, 0 ≤ β*α-r*mixedSlope w p y := by
  obtain ⟨_,hRight,_,_⟩ := Mata2024.Bridges.concaveRightSlopes w (β*α/r)
    hw.2.2.1 hw.2.2.2.1
  have H (y : ℝ) : mixedSlope w p y ≤ β*α/r := by
    unfold mixedSlope
    split_ifs with h
    · exact (hRight 0 le_rfl).2
    · have hpos : 0<y := lt_of_not_ge h
      have hR := (hRight y hpos.le).2
      have hL := (Mata2024.Bridges.leftSlopeFromLeft w (β*α/r)
        hw.1 hw.2.2.1 hw.2.2.2.1 y hpos).2.2
      have h := add_le_add (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left hL hp.1)
      linarith
  intro y
  have h := (le_div_iff₀ hr).mp (H y)
  linarith
