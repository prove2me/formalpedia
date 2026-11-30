-- Prove2me | Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModelStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:17.48438+00:00
-- url     : https://prove2.me/theorems/231073a3-aa4e-4d3a-85f3-605511220f58
-- title:
--   Exists Largest Model Statement
-- statement:
--   Definitions and structural lemmas for Exists Largest Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLargestModelStatement.lean

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModel
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries


