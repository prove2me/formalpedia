-- Prove2me | Definitions.hex_a8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:14:00.36812+00:00
-- url     : https://prove2.me/theorems/a88534ae-c881-5f30-bbc4-07d7bd1c5458
-- title:
--   Lintegral Unipotent Cell Pos Lt Top Continuous Statement
-- statement:
--   Definitions and structural lemmas for Lintegral Unipotent Cell Pos Lt Top Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuousStatement.lean

import Mathlib
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CellDec
open scoped ENNReal


