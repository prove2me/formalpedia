-- Prove2me | Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqTmulOneOfMonodromyFrobeniusFiltration
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqTmulOneOfMonodromyFrobeniusFiltration
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:09.384955+00:00
-- url     : https://prove2.me/theorems/683a5759-4ab2-5e50-8e34-813562b75dd4
-- title:
--   Exists Eq Tmul One Of Monodromy Frobenius Filtration
-- statement:
--   Definitions and structural lemmas for Exists Eq Tmul One Of Monodromy Frobenius Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqTmulOneOfMonodromyFrobeniusFiltration.lean

import Mathlib
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisInclStatement
import Definitions.hex_3f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusTensorCrisToSemistableCommStatement
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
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


