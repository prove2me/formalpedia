-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_TH_GKMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:57.312341+00:00
-- url     : https://prove2.me/submissions/5f14b4f6-167f-486f-972e-65ff585dc660

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (p q : ℕ) : Nonempty (GKMod p q) := ⟨gkTriv p q⟩
end Formalism.MainNotions.DIV.Inh
