-- Prove2me | Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCount
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCount
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:17:54.37498+00:00
-- url     : https://prove2.me/theorems/bfc48208-8498-47d7-8dbb-c60fe492d4b8
-- title:
--   Twisted Phi Gamma Model Sen Weight Count
-- statement:
--   Definitions and structural lemmas for Twisted Phi Gamma Model Sen Weight Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedPhiGammaModelSenWeightCount.lean

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_1a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightSubquotientModelMemResiduesStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusionStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleLetterDataWindowArithmeticStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityLatticeCountRelationStatement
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
namespace GlobalTheory.ModelCount
end GlobalTheory.ModelCount


