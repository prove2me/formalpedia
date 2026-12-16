-- Prove2me | Definitions.hex_99.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodAdmissibleOfIntegralPeriodRows
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodAdmissibleOfIntegralPeriodRows
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:27:05.537911+00:00
-- url     : https://prove2.me/theorems/997d2af5-0ef5-5809-8b56-68f603adb0be
-- title:
--   Period Admissible Of Integral Period Rows
-- statement:
--   Definitions and structural lemmas for Period Admissible Of Integral Period Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PeriodAdmissibleOfIntegralPeriodRows.lean

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VAddNonnegOfInt
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodZeroOfClassPeriodDecompositionAlStatement
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


