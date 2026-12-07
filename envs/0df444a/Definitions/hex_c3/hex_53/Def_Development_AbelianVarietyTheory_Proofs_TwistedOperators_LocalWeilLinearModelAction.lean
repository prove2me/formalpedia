-- Prove2me | Definitions.hex_c3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalWeilLinearModelAction
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalWeilLinearModelAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:35:24.213487+00:00
-- url     : https://prove2.me/theorems/c35357ec-8083-5764-a8a2-ca194e6c2fc0
-- title:
--   Local Weil Linear Model Action
-- statement:
--   Definitions and structural lemmas for Local Weil Linear Model Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalWeilLinearModelAction.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_b6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalGoodPlaceEquivariant
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.ShapeUVAny
open GlobalTheory.ShapeUV
end GlobalTheory.ShapeUVAny


