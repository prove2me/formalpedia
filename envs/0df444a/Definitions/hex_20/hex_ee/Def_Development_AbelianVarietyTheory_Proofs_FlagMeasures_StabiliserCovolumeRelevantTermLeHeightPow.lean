-- Prove2me | Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeRelevantTermLeHeightPow
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeRelevantTermLeHeightPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:17:27.465211+00:00
-- url     : https://prove2.me/theorems/20ee5117-6770-5354-8971-e64281b31a2a
-- title:
--   Stabiliser Covolume Relevant Term Le Height Pow
-- statement:
--   Definitions and structural lemmas for Stabiliser Covolume Relevant Term Le Height Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserCovolumeRelevantTermLeHeightPow.lean

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTermStatement
import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_89.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeLeRootCoordinateCoverStatement
import Definitions.hex_eb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadMinorGramMatrixConstDoubleCosetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LoopVol
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LoopVol
end


