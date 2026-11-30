-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.XT.symm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:30:57.233728+00:00
-- url     : https://prove2.me/submissions/56977e80-27a4-4097-8d1a-148b2d6de6e0

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
namespace XT
theorem _root_.solution (D : D7) {Y : Type} [AddCommGroup Y] [Module (𝓞 D.host.E) Y] (c : 𝓞 D.host.E) (χ : XT D Y) :
    (XT.mk D Y).symm (c • χ) = integersConjugation D c • (XT.mk D Y).symm χ := rfl
end XT
end Formalism.MainNotions.DIV.Inh
