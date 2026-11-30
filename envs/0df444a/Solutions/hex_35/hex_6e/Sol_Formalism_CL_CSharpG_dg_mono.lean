-- Prove2me | solution 1 for Formalism.CL.CSharpG.dg_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:54:16.941788+00:00
-- url     : https://prove2.me/submissions/31497674-e0a0-44c8-b248-7b7d7c4f876f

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
theorem _root_.solution {D D' : ℕ} {f : PowerSeries ℚ_[p]} (h : D ≤ D') (hf : Dg p D f) : Dg p D' f :=
  fun b hb => hf b (by omega)
end Formalism.CL.CSharpG
