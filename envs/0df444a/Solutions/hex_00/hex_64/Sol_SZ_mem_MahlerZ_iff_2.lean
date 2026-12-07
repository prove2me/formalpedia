-- Prove2me | solution 2 for SZ.mem_MahlerZ_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:08.997892+00:00
-- url     : https://prove2.me/submissions/730835fe-37c8-4f7c-b201-ba916fd97b10

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_87.hex_e1.Def_SZ_Defs
set_option autoImplicit false
open SZ
open Int
theorem solution {α : ℝ} :
    α ∈ MahlerZ ↔ 1 < α ∧ ∃ ξ : ℝ, ξ ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → Even ⌊ξ * α ^ n⌋ := by 
  exact Iff.rfl
