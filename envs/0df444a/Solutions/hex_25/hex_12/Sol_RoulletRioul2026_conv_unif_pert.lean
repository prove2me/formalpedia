-- Prove2me | solution 1 for RoulletRioul2026.conv_unif_pert
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:14:27.654591+00:00
-- url     : https://prove2.me/submissions/19bcab98-8c83-4c0b-ba78-992f6a30bc82

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem zmod3_cases (g : ZMod 3) : g = 0 ∨ g = 1 ∨ g = 2 := by
  revert g; decide

theorem sub3_00 : (0 : ZMod 3) - 0 = 0 := by decide
theorem sub3_01 : (0 : ZMod 3) - 1 = 2 := by decide
theorem sub3_02 : (0 : ZMod 3) - 2 = 1 := by decide
theorem sub3_10 : (1 : ZMod 3) - 0 = 1 := by decide
theorem sub3_11 : (1 : ZMod 3) - 1 = 0 := by decide
theorem sub3_12 : (1 : ZMod 3) - 2 = 2 := by decide
theorem sub3_20 : (2 : ZMod 3) - 0 = 2 := by decide
theorem sub3_21 : (2 : ZMod 3) - 1 = 1 := by decide
theorem sub3_22 : (2 : ZMod 3) - 2 = 0 := by decide

theorem conv_unif_pert_arch (ε δ : ZMod 3 → ℝ) (hε : ∑ j, ε j = 0) (hδ : ∑ j, δ j = 0) :
    conv (unif3 + ε) (unif3 + δ) = unif3 + conv ε δ := by
  rw [sum_zmod3] at hε hδ
  funext g
  rcases zmod3_cases g with rfl | rfl | rfl <;>
  simp (config := {decide := true}) only [conv, sum_zmod3, unif3, Pi.add_apply, sub3_00, sub3_01, sub3_02, sub3_10, sub3_11, sub3_12, sub3_20, sub3_21, sub3_22] <;> linear_combination (1/3 : ℝ) * hε + (1/3 : ℝ) * hδ



end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution (ε δ : ZMod 3 → ℝ) (hε : ∑ j, ε j = 0) (hδ : ∑ j, δ j = 0) :
    conv (unif3 + ε) (unif3 + δ) = unif3 + conv ε δ := by
  apply RoulletRioul2026.conv_unif_pert_arch <;> assumption
