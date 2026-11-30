-- Prove2me | solution 1 for Formalism.CL.CSharp.Zp_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:02:28.797029+00:00
-- url     : https://prove2.me/submissions/c2105ebf-6b96-4571-b9ed-02357c29fd8f

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp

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
theorem _root_.solution (n : ℕ) : Zp p ^ n = Polynomial.C ((p : ℚ_[p])⁻¹ ^ n) *
    (Polynomial.X ^ ((p - 1) * n) * (Polynomial.X + Polynomial.C (-(p : ℚ_[p]))) ^ n) := by
  simp only [Zp, mul_pow, Polynomial.C_pow, ← pow_mul]
  ring
end Formalism.CL.CSharp
