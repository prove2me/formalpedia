-- Prove2me | Definitions.hex_78.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:21.190578+00:00
-- url     : https://prove2.me/theorems/788b67be-a0a1-5e0f-9368-5cd825964c96
-- title:
--   Exists Crystalline Char Jump One
-- statement:
--   Definitions and structural lemmas for Exists Crystalline Char Jump One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallineCharJumpOne.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicPeriodLocalPrimeStatement
import Definitions.hex_ed.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisPeriodRatioMemUnramifiedStatement
import Definitions.hex_cc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedCharacterOfEigenUnitStatement
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisCharacterOfBcrisUnitFilOneStatement
import Definitions.hex_d6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousIntegralUnitCharOfCharStatement
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharacterJumpOneAtEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Classical
namespace GlobalTheory.LTChar
end GlobalTheory.LTChar


