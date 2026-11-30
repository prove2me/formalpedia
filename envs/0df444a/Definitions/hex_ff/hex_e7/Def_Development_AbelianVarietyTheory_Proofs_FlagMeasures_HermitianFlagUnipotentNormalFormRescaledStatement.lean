-- Prove2me | Definitions.hex_ff.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagUnipotentNormalFormRescaledStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagUnipotentNormalFormRescaledStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-25T08:51:31.903897+00:00
-- url     : https://prove2.me/theorems/ffe700c1-8d24-540a-9baf-5afc87975d33
-- title:
--   Hermitian Flag Unipotent Normal Form Rescaled Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Flag Unipotent Normal Form Rescaled Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianFlagUnipotentNormalFormRescaledStatement.lean

import Mathlib
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagUnipotentNormalFormRescaled
import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_37.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemFlagUnipotentIffOrderedEichlerProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical


