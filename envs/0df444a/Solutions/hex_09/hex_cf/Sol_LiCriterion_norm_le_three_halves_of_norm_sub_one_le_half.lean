-- Prove2me | solution 1 for LiCriterion.norm_le_three_halves_of_norm_sub_one_le_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:53:20.786664+00:00
-- url     : https://prove2.me/submissions/ccd33435-a25f-41ea-bac9-90713e597277

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne

set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section
namespace LiCriterion
theorem _root_.solution {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖w‖ ≤ (3 / 2 : ℝ) := by
  have hw' : (w - 1) + 1 = w := sub_add_cancel w (1 : ℂ)
  have h := norm_add_le (w - 1) (1 : ℂ)
  have h' := h
  rw [hw'] at h'
  have h'' := h'
  rw [norm_one] at h''
  -- h'' : ‖w‖ ≤ ‖w - 1‖ + 1, hw : ‖w - 1‖ ≤ 1 / 2
  calc ‖w‖ ≤ ‖w - 1‖ + 1 := h''
    _ ≤ 1 / 2 + 1 := by linarith
    _ = 3 / 2 := by norm_num
end LiCriterion
