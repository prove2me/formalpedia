-- Prove2me | Definitions.hex_4f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsSameRowSameWeightSameLocalData
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsSameRowSameWeightSameLocalData
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:51:19.719147+00:00
-- url     : https://prove2.me/theorems/4fa78e57-3aee-594e-8645-5c8c245b714c
-- title:
--   Terms Same Row Same Weight Same Local Data
-- statement:
--   Definitions and structural lemmas for Terms Same Row Same Weight Same Local Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermsSameRowSameWeightSameLocalData.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_0d.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictAll
import Definitions.hex_39.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCoset
import Definitions.hex_11.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataGlobalTermIndependentOfRepresentativeStatement
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermsSameDoubleCosetSameLocalDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermOp NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocOver.TermSame
end GlobalTheory.LocOver.TermSame


