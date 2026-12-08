-- Prove2me | solution 3 for SZ.mem_MahlerZ_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:28.557625+00:00
-- url     : https://prove2.me/submissions/b3c06c61-198f-4d97-9edb-8c229b28c6c3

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
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold Even; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
