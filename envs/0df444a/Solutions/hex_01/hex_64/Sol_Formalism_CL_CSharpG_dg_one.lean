-- Prove2me | solution 1 for Formalism.CL.CSharpG.dg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:40:59.786143+00:00
-- url     : https://prove2.me/submissions/bdb8925e-22b2-4c5e-a512-3b6a5b15d7cf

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
theorem _root_.solution : Dg p 0 (1 : PowerSeries ℚ_[p]) := by
  intro b hb; rw [coeff_one, if_neg (by omega)]
end Formalism.CL.CSharpG
