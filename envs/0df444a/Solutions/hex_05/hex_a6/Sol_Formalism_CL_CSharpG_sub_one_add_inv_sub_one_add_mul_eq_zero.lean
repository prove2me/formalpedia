-- Prove2me | solution 1 for Formalism.CL.CSharpG.sub_one_add_inv_sub_one_add_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:06:15.067173+00:00
-- url     : https://prove2.me/submissions/0685b1d7-0520-4491-b835-ff23932fdaae

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (k : ℕ) :
    x ^ k * (x⁻¹) ^ (k + 1) = x⁻¹ := by
  rw [inv_pow, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), one_mul]
end Formalism.CL.CSharpG
