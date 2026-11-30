-- Prove2me | Definitions.hex_68.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightSubquotientModelMemResidues
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightSubquotientModelMemResidues
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:21.237053+00:00
-- url     : https://prove2.me/theorems/68ab3469-e309-430a-90a0-243c9c3dd45f
-- title:
--   Sen Weight Subquotient Model Mem Residues
-- statement:
--   Definitions and structural lemmas for Sen Weight Subquotient Model Mem Residues, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenWeightSubquotientModelMemResidues.lean

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_64.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPushOfSurjective
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHomStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicitySubquotientLatticeLeStatement
import Definitions.hex_fe.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSenWeightMemWeightResiduesStatement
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
namespace GlobalTheory.Models
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
end GlobalTheory.Models


