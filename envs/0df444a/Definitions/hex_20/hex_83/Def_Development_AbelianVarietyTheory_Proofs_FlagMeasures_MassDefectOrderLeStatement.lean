-- Prove2me | Definitions.hex_20.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassDefectOrderLeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassDefectOrderLeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:17:35.985426+00:00
-- url     : https://prove2.me/theorems/2083b1d6-309d-5c38-9d22-203de6dbfa08
-- title:
--   Mass Defect Order Le Statement
-- statement:
--   Definitions and structural lemmas for Mass Defect Order Le Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassDefectOrderLeStatement.lean

import Mathlib
import Definitions.hex_12.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassDefectOrderLe
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical


