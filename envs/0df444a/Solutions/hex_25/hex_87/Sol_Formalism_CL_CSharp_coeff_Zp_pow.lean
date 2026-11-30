-- Prove2me | solution 1 for Formalism.CL.CSharp.coeff_Zp_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:52.988854+00:00
-- url     : https://prove2.me/submissions/a319c304-daeb-4195-99ab-790ff469f6e6

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Theorems.hex_0d.hex_7d.Thm_Formalism_CL_CSharp_Zp_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharp
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharp
theorem _root_.solution (n m : ℕ) : (Zp p ^ n).coeff m =
    if (p - 1) * n ≤ m then (p : ℚ_[p])⁻¹ ^ n *
      ((-(p : ℚ_[p])) ^ (n - (m - (p - 1) * n)) * (n.choose (m - (p - 1) * n) : ℚ_[p]))
    else 0 := by
  rw [Zp_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs
  · rw [Polynomial.coeff_X_add_C_pow]
  · rw [mul_zero]
end Formalism.CL.CSharp
