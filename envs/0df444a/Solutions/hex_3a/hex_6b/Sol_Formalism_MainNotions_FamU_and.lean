-- Prove2me | solution 1 for Formalism.MainNotions.FamU.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:29:20.798948+00:00
-- url     : https://prove2.me/submissions/dd771e98-99d1-49a9-8dff-37054396c375

import Definitions.hex_cd.hex_4d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfPartStatementsWithDelta
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
variable {eps : ℝ}
namespace Formalism.MainNotions
namespace FamU
theorem _root_.solution {Fm : FamP eps} {P Q : (D : D7) → D.what₂.Word → Prop} (h : FamU Fm P) (h' : FamU Fm Q) :
    FamU Fm fun D u => P D u ∧ Q D u := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨max a b, fun x hx hx1 i u hs =>
    ⟨ha x (le_of_max_le_left hx) hx1 i u hs, hb x (le_of_max_le_right hx) hx1 i u hs⟩⟩
end FamU
end Formalism.MainNotions
