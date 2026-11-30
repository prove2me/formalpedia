-- Prove2me | solution 1 for BN.truncSq_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:28.670409+00:00
-- url     : https://prove2.me/submissions/5eb50a2c-5e8b-431c-bcbf-4dcfac4a4562

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution {ti x : ℝ} (h : ti ≤ x) : truncSq ti x = (x - ti) ^ 2 := by
  simp [truncSq, max_eq_left (sub_nonneg.mpr h)]
end BN
