-- Prove2me | Definitions.hex_12.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassDefectOrderLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassDefectOrderLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:08:12.333819+00:00
-- url     : https://prove2.me/theorems/12c56cd1-b7fd-57f9-b29f-557cb5af8591
-- title:
--   Mass Defect Order Le
-- statement:
--   Definitions and structural lemmas for Mass Defect Order Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassDefectOrderLe.lean

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_dd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTermsStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBoundStatement
import Definitions.hex_f0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesDefectOrderShareLeStatement
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataMassEqSumFrameClassesStatement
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
namespace GlobalTheory.DefectShare
end GlobalTheory.DefectShare


