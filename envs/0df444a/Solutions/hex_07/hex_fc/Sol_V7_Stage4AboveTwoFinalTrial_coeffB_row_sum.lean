-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.coeffB_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:05:21.956054+00:00
-- url     : https://prove2.me/submissions/7f1cd34b-e3a1-472b-bb09-f390bc190e2f

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_b8.hex_eb.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_support
import Theorems.hex_6f.hex_20.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_row_sum
import Theorems.hex_36.hex_b9.Thm_V7_Stage3BelowTwoS3F_coeffC_row_sum
import Theorems.hex_8b.hex_78.Thm_V7_Stage3BelowTwoS3F_coeffC_support


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eta : ℝ) (n : ℕ) (hp : 2 < p)
    (heta : 0 < eta) (hn : 1 ≤ n) :
    ∀ k < n, (∑ i ∈ Finset.range (k + 2), coeffB p eta n (k + 1) i) = 0 := by
  intro k hk
  simp_rw [coeffB]
  rw [Finset.sum_sub_distrib]
  have hsupp : coeffC p eta n k (k + 1) = 0 :=
    coeffC_support p eta n k (k + 1) (by omega)
  rw [Finset.sum_range_succ, hsupp, add_zero,
    coeffC_row_sum p eta n hp heta hn k (by omega),
    coeffC_row_sum p eta n hp heta hn (k + 1) (by omega)]
  ring
end V7.Stage4AboveTwoFinalTrial
