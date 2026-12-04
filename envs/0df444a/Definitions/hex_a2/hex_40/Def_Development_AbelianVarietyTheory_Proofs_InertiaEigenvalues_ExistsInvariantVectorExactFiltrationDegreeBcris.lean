-- Prove2me | Definitions.hex_a2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantVectorExactFiltrationDegreeBcris
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantVectorExactFiltrationDegreeBcris
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:59:33.717066+00:00
-- url     : https://prove2.me/theorems/a240aa09-632a-536f-b939-f9f0385319f9
-- title:
--   Exists Invariant Vector Exact Filtration Degree Bcris
-- statement:
--   Definitions and structural lemmas for Exists Invariant Vector Exact Filtration Degree Bcris, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantVectorExactFiltrationDegreeBcris.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e0.hex_38.Def_Formalism_SharpRestriction_LevelLetterCocycles_JInvJumpGen
import Definitions.hex_ab.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbeddingIdempotentTensor
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvMemDeRhamFilNegOfExactDegree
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


