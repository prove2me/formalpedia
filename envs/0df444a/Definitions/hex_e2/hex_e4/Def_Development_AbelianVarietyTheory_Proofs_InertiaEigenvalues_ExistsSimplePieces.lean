-- Prove2me | Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSimplePieces
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSimplePieces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:01:01.502416+00:00
-- url     : https://prove2.me/theorems/e2e47cba-b0b1-45ac-ac8d-fa1ddc64a5a2
-- title:
--   Exists Simple Pieces
-- statement:
--   Definitions and structural lemmas for Exists Simple Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSimplePieces.lean

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_64.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPushOfSurjective
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHomStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityAdditiveExactSequenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Models
open GlobalTheory.PhiGam GlobalTheory.AdmLoc
open scoped LaurentSeries PowerSeries
end GlobalTheory.Models


