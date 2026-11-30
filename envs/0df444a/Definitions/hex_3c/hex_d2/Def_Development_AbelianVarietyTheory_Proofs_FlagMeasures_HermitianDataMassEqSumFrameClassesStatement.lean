-- Prove2me | Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataMassEqSumFrameClassesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataMassEqSumFrameClassesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-25T07:24:18.238814+00:00
-- url     : https://prove2.me/theorems/3cd25729-6ef6-410f-a6e1-55888f5b9e87
-- title:
--   Hermitian Data Mass Eq Sum Frame Classes Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Data Mass Eq Sum Frame Classes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDataMassEqSumFrameClassesStatement.lean

import Mathlib
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataMassEqSumFrameClasses
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermLat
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


