-- Prove2me | Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealEqOfLocalSpansEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealEqOfLocalSpansEqStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:53.495482+00:00
-- url     : https://prove2.me/theorems/e16d89a0-0dcd-5588-98fd-da445487467c
-- title:
--   Fractional Ideal Eq Of Local Spans Eq Statement
-- statement:
--   Definitions and structural lemmas for Fractional Ideal Eq Of Local Spans Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FractionalIdealEqOfLocalSpansEqStatement.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealEqOfLocalSpansEq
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


