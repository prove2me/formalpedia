-- Prove2me | solution 3 for V7.Stage4AboveTwoFinalTrial.coeffB_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:53.192643+00:00
-- url     : https://prove2.me/submissions/7dc38691-db21-4c22-91f3-2c36c6be79c1

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial
theorem solution {p eta : ℝ} {n : ℕ} :
    coeffB p eta n 0 0 = -1 := by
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
  | (try unfold coeffB; try unfold eta; first | rfl | simp_all | ring | omega | grind | aesop)
