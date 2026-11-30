-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.coeffB_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:30:37.212287+00:00
-- url     : https://prove2.me/submissions/a01fdfb1-9fc6-4e49-9ac0-6a41856c47cc

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Theorems.hex_8b.hex_78.Thm_V7_Stage3BelowTwoS3F_coeffC_support
import Theorems.hex_36.hex_b9.Thm_V7_Stage3BelowTwoS3F_coeffC_row_sum

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    ∀ k < n, (∑ i ∈ Finset.range (k + 2), coeffB n (k + 1) i) = 0 := by
  intro k hk
  simp_rw [coeffB]
  rw [Finset.sum_sub_distrib]
  have hsupp : coeffC n k (k + 1) = 0 := coeffC_support n k (k + 1) (by omega)
  rw [Finset.sum_range_succ, hsupp, add_zero,
    coeffC_row_sum n hn k (by omega), coeffC_row_sum n hn (k + 1) (by omega)]
  ring
end V7.Stage3BelowTwoS3F
