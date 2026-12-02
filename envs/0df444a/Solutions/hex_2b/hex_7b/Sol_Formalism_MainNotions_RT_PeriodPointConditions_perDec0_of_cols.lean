-- Prove2me | solution 1 for Formalism.MainNotions.RT.PeriodPointConditions.perDec0_of_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:33.282419+00:00
-- url     : https://prove2.me/submissions/f0586913-a16d-4c08-b490-255c7f4c13ce

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT Formalism.MainNotions.RT.PeriodPointConditions
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [local instance] MemberForms.clsPFin
namespace Formalism.MainNotions.RT.PeriodPointConditions
theorem _root_.solution {D : D7} (C : Formalism.L2.Forms.ColsTiedSym D) (h : ∀ u, PerDec0At (C.forms u)) (u : D.what₂.Word) :
    PerDec0 D u := ⟨_, _, C.forms u, h u⟩
end Formalism.MainNotions.RT.PeriodPointConditions
