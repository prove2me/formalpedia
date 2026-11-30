-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.Pinned.of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:33.359699+00:00
-- url     : https://prove2.me/submissions/97dad240-3cb7-4cc6-b11c-b92f1a172fe2

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_62.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
namespace Pinned
theorem _root_.solution {T : Core D} (h : LawsM T) : Pinned T := ⟨h.pins, h.half, h.evalWD, h.unf, h.unTest⟩
end Pinned
end GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
