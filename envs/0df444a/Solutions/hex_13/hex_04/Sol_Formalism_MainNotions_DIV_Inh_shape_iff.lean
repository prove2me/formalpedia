-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.shape_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:22.57132+00:00
-- url     : https://prove2.me/submissions/1a236e5f-24ee-4a09-afb9-9685ed92bb08

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Theorems.hex_af.hex_50.Thm_Formalism_MainNotions_DIV_Inh_shape_congr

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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D} {X : Inst D L}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (E E' : Ent D) : Shape D L X E ↔ Shape D L X E' := ⟨fun h => shape_congr h E', fun h => shape_congr h E⟩
end Formalism.MainNotions.DIV.Inh
