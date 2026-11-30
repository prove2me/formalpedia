-- Prove2me | solution 1 for BN.a0_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:18.55554+00:00
-- url     : https://prove2.me/submissions/8ca90c7d-31ac-4a1c-aefb-a720238fbc33

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Theorems.hex_2c.hex_4a.Thm_BN_m_zero


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) : 0 < a0 t q := by
  rw [a0, m_zero]
  have hsum : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ ↦ (hq i).le
  exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hsum)
end BN
