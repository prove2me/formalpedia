-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.ramE_plF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:25.277529+00:00
-- url     : https://prove2.me/submissions/7aafec80-6666-4dd1-bdd3-7cca06565414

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
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) :
    LChain2.ramE (plF D w) = (D.what₂.places.ramIdx w : ℝ) := by
  rw [D.ram_eq w]; rfl
end Formalism.L2.GlobalTheoryTheory.FamRec
