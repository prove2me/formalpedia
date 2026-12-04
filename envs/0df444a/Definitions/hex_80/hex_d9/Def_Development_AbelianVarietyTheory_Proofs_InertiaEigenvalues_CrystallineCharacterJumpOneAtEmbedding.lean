-- Prove2me | Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharacterJumpOneAtEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharacterJumpOneAtEmbedding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:47:07.832969+00:00
-- url     : https://prove2.me/theorems/80d9b6d1-17fa-5873-a7fc-6a46543106f9
-- title:
--   Crystalline Character Jump One At Embedding
-- statement:
--   Definitions and structural lemmas for Crystalline Character Jump One At Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineCharacterJumpOneAtEmbedding.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_1e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantVectorExactFiltrationDegreeBcrisStatement
import Definitions.hex_a3.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysCharacterOfCrystallineVectorsStatement
import Definitions.hex_04.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharacterJumpsOfExactDegreeStatement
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
namespace GlobalTheory.HWL
end GlobalTheory.HWL


