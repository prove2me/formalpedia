-- Prove2me | Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalObjectFamilyClassesDetermineRows
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalObjectFamilyClassesDetermineRows
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:14.296152+00:00
-- url     : https://prove2.me/theorems/c33ef912-5f0b-5f30-bb4e-1a02dbf5fd25
-- title:
--   Exists Local Object Family Classes Determine Rows
-- statement:
--   Definitions and structural lemmas for Exists Local Object Family Classes Determine Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalObjectFamilyClassesDetermineRows.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermLiesOverLocalDatumAfterIsometryStatement
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseDataOfGlobalTermStatement
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitRepsOver
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeToStatement
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsAtPointOfRelevantTermRelevantFiniteStatement
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsSameRowSameWeightSameLocalDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs
open scoped Classical
namespace GlobalTheory.FamGen
open Formalism.MainNotions.S.Lat GlobalTheory.LocOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.FamGen


