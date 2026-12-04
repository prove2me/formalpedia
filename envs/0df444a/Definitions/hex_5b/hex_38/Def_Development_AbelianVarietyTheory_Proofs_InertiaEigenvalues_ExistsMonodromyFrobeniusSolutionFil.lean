-- Prove2me | Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyFrobeniusSolutionFil
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyFrobeniusSolutionFil
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:45.720224+00:00
-- url     : https://prove2.me/theorems/5b386702-58f5-5555-b105-55555830c5aa
-- title:
--   Exists Monodromy Frobenius Solution Fil
-- statement:
--   Definitions and structural lemmas for Exists Monodromy Frobenius Solution Fil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonodromyFrobeniusSolutionFil.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_03.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystallineStatement
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisInclStatement
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTensorSemistablePeriodRingSurjectiveStatement
import Definitions.hex_3f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusTensorCrisToSemistableCommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
namespace GlobalTheory.PMon
end GlobalTheory.PMon


