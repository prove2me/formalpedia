-- Prove2me | Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledLocalDualCoeffEqGlobalCoeffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledLocalDualCoeffEqGlobalCoeffStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:01.297643+00:00
-- url     : https://prove2.me/theorems/51eb0f04-ca55-5cbe-bc02-5828fcca4da6
-- title:
--   Scaled Local Dual Coeff Eq Global Coeff Statement
-- statement:
--   Definitions and structural lemmas for Scaled Local Dual Coeff Eq Global Coeff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ScaledLocalDualCoeffEqGlobalCoeffStatement.lean

import Mathlib
import Definitions.hex_fb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledLocalDualCoeffEqGlobalCoeff
import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar


