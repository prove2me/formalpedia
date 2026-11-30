-- Prove2me | solution 1 for Formalism.CL.CSharpG.dg_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:22:39.553598+00:00
-- url     : https://prove2.me/submissions/00fd41c3-4990-4cd5-baca-0a4d48e6447d

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_d2.hex_65.Thm_Formalism_CL_CSharpG_dg_mul
import Theorems.hex_01.hex_64.Thm_Formalism_CL_CSharpG_dg_one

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
theorem _root_.solution {D : ℕ} {f : PowerSeries ℚ_[p]} (hf : Dg p D f) : ∀ n : ℕ, Dg p (n * D) (f ^ n)
  | 0 => by rw [zero_mul, pow_zero]; exact dg_one
  | n + 1 => by rw [pow_succ, Nat.succ_mul]; exact dg_mul (solution hf n) hf
end Formalism.CL.CSharpG
