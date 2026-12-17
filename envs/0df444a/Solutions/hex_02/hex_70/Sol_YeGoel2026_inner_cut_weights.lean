-- Prove2me | solution 1 for YeGoel2026.inner_cut_weights
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:15:56.496357+00:00
-- url     : https://prove2.me/submissions/8134e98b-e3e0-423e-8885-78055c612b2f

import Mathlib
import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace YeGoel2026

theorem inner_cut_weights_arch (q : ℝ) (hq : 0 < q) :
    2 * q / (3 * q + 2) < 2 / 3 ∧
      1 / 3 - 1 / (q + 1) < 1 - 2 * (1 / (2 * q + 2)) - 2 * q / (3 * q + 2) := by
  have hb : 2 * q / (3 * q + 2) < 2 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hb, ?_⟩
  have e : 2 * (1 / (2 * q + 2)) = 1 / (q + 1) := by
    field_simp
  rw [e]
  linarith

end YeGoel2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open YeGoel2026 in
theorem solution (q : ℝ) (hq : 0 < q) :
    2 * q / (3 * q + 2) < 2 / 3 ∧
      1 / 3 - 1 / (q + 1) < 1 - 2 * (1 / (2 * q + 2)) - 2 * q / (3 * q + 2) := by
  apply YeGoel2026.inner_cut_weights_arch <;> assumption
