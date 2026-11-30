-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.gainD_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:53:36.507468+00:00
-- url     : https://prove2.me/submissions/27de739e-4408-4b60-a7c5-81df825edd91

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (j : ℕ) {w : D.what₂.places.Pl} (hw : w ∉ L.supp) : L.gainD j w = 0 := by
  unfold SizeData₂.gainD
  split_ifs
  · rfl
  · exact L.gain_supp j w hw
end Formalism.L2.GlobalTheoryTheory.FamRec
