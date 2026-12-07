-- Prove2me | Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLocalSectionBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLocalSectionBoundsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:51:43.30078+00:00
-- url     : https://prove2.me/theorems/a0dc54a5-f37a-5eeb-be73-d8fafe81df78
-- title:
--   Exists Local Section Bounds Statement
-- statement:
--   Definitions and structural lemmas for Exists Local Section Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLocalSectionBoundsStatement.lean

import Mathlib
import Definitions.hex_85.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLocalSectionBounds
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants GlobalTheory.ThA


