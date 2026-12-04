-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.sgRec_eq_sgFl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:26:32.923297+00:00
-- url     : https://prove2.me/submissions/1bbb2155-47aa-47c3-ade7-f7545e3cc2ad

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_c9.hex_85.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Indef Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution (L : SizeData₂ D) (u : D.what₂.Word) : sgRec L u = Formalism.L2.G.ServJoint.sgFl L u := rfl
end Formalism.L2.DIV.Cons
