-- Prove2me | Definitions.hex_01.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSenWeightMemWeightResidues
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSenWeightMemWeightResidues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:08.731724+00:00
-- url     : https://prove2.me/theorems/01b07b1d-d7ae-4612-84a1-bdb4bbb0d9d6
-- title:
--   Model Sen Weight Mem Weight Residues
-- statement:
--   Definitions and structural lemmas for Model Sen Weight Mem Weight Residues, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSenWeightMemWeightResidues.lean

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicitySubquotientLatticeLeStatement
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


