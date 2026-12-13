-- Prove2me | solution 2 for FD1D.DeletionRule.kernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:06:02.558308+00:00
-- url     : https://prove2.me/submissions/9adb6858-b480-4c25-86bf-fcd4887b0aac

import Mathlib
import Definitions.hex_5c.hex_65.Def_FD1D_Basic
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators Topology
open Filter Matrix
open FD1D.DeletionRule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
theorem solution (R : DeletionRule ι m) (x y : InventoryState ι m) :
    R.kernel x y =
      ∑ d, ∑ a, if InventoryState.move x d a = y then
        R.prob x d * (1 / Fintype.card ι : ℝ) else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
