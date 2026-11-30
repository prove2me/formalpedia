-- Prove2me | solution 1 for Formalism.CL.CSharpG.bd_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:41:42.476798+00:00
-- url     : https://prove2.me/submissions/d16692f2-a54d-4ff9-9afe-1b22871a82e4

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
theorem _root_.solution {α c : ℝ} {f : PowerSeries ℚ_[p]} (hf : Bd p α c f) : Bd p α c (-f) := by
  intro b; rw [map_neg, norm_neg]; exact hf b
end Formalism.CL.CSharpG
