-- Prove2me | solution 1 for Formalism.CL.CSharpG.level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:56:28.505831+00:00
-- url     : https://prove2.me/submissions/6e8b8ba9-fd59-4bca-a174-d95965aacf9f

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_e6.hex_2c.Thm_Formalism_CL_CSharpG_level_zero
import Theorems.hex_d5.hex_0f.Thm_Formalism_CL_CSharpG_level_succ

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
theorem _root_.solution : ∀ g : ℕ, Level p g
  | 0 => level_zero
  | g + 1 => level_succ (solution g)
end Formalism.CL.CSharpG
