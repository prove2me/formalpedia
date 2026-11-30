-- Prove2me | solution 2 for P2M_BN___add_a0_ne_zero_0566909c5143
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:46:34.652573+00:00
-- url     : https://prove2.me/submissions/f2cf17a1-0836-40ff-bca4-3f7ccc63bb7e

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Theorems.hex_5b.hex_5b.Thm_P2M_BN___add_a0_pos_84b1b4add9fa

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) : γ + a0 t q ≠ 0 :=
  (γ_add_a0_pos t q γ hq hγ).ne'
end BN
