-- Prove2me | Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualityDegreeOneContinuousCocycles
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualityDegreeOneContinuousCocycles
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:03:23.521049+00:00
-- url     : https://prove2.me/theorems/103e09b2-4e8a-5c09-b98a-b4c069ebb619
-- title:
--   Tate Duality Degree One Continuous Cocycles
-- statement:
--   Definitions and structural lemmas for Tate Duality Degree One Continuous Cocycles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDualityDegreeOneContinuousCocycles.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_36.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalTatePairingBilinearStatement
import Definitions.hex_0b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupOneCocyclesAnticommUpToCoboundaryStatement
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleMemCoboundariesOfTateOrthogonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory
end GlobalTheory


