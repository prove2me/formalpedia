-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.ExtendedAllConclusions.toAllConjugates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:38:09.591009+00:00
-- url     : https://prove2.me/submissions/589a1019-6504-4cf0-9550-a509f4403c0c

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Theorems.hex_c8.hex_78.Thm_Formalism_MainNotions_ColumnSystems_HerrExtensionClass_toGrowthBound
import Theorems.hex_33.hex_73.Thm_Formalism_MainNotions_ColumnSystems_ExtendedKappaBound_toKappaBound
import Theorems.hex_0d.hex_52.Thm_Formalism_MainNotions_ColumnSystems_ExtendedDichotomy_toDegreeDichotomy
import Theorems.hex_ac.hex_dc.Thm_Formalism_MainNotions_ColumnSystems_ExtendedModelRank_toModelLatticeRank
import Theorems.hex_9f.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_ExtendedOrderBound_toOrderBoundDigits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems
namespace ExtendedAllConclusions
theorem _root_.solution {D : Formalism.BasicNotions.D7} {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc Cs : ℝ}
    (h : ExtendedAllConclusions D C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc Cs) :
    ExportAllConjugates D C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc Cs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := h
  exact ⟨h1.toGrowthBound, h2.toKappaBound, h3, h4, h5.toDegreeDichotomy, h6.toModelLatticeRank, h7.toOrderBoundDigits⟩
end ExtendedAllConclusions
end Formalism.MainNotions.ColumnSystems
