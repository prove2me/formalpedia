-- Prove2me | Definitions.hex_ab.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:03.242111+00:00
-- url     : https://prove2.me/theorems/ab042638-85c6-53f8-8025-1eae2fda194b
-- title:
--   Hom To Character Line Eq Zero
-- statement:
--   Definitions and structural lemmas for Hom To Character Line Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HomToCharacterLineEqZero.lean

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_64.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPushOfSurjective
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHomStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicitySubquotientLatticeLeStatement
import Definitions.hex_b2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightsCloseOfHeightGammaConditionsStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleLetterDataWindowArithmeticStatement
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
namespace GlobalTheory.Models
end GlobalTheory.Models


