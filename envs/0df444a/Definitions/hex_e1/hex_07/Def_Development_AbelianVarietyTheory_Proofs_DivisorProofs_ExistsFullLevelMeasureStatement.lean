-- Prove2me | Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLevelMeasureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLevelMeasureStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T15:33:23.359727+00:00
-- url     : https://prove2.me/theorems/e107d02f-3bee-59f2-b582-dfcf7a347409
-- title:
--   Exists Full Level Measure Statement
-- statement:
--   Definitions and structural lemmas for Exists Full Level Measure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFullLevelMeasureStatement.lean

import Mathlib
import Definitions.hex_72.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLevelMeasure
import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop


