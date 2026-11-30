-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Inst.instance_ring_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:25:54.265083+00:00
-- url     : https://prove2.me/submissions/51ab0841-1e66-49b1-962d-ab743bb1a31a

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_44.hex_ff.Def_Formalism_MahlerMeasure_WithMargin
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Theorems.hex_ac.hex_af.Thm_Formalism_MainNotions_flipOneThree_admissible_dvr_of_unramified_quadratic_setting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree
open MvPolynomial Finset Formalism.MainNotions.G
attribute [instance] Inst.ringW Inst.domW Inst.dvrW Inst.fieldQ Inst.algW Inst.ring Inst.dom Inst.dvr Inst.fieldK
  Inst.algO
namespace Formalism.MainNotions.flipOneThree
namespace Inst
theorem _root_.solution (X : Inst) : AdmissibleDVR X.L.p X.L.n' X.O := admissible_dvr_of_unramified_quadratic_setting X.std
end Inst
end Formalism.MainNotions.flipOneThree
