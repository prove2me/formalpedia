-- Prove2me | Definitions.hex_d9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanQ
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanQ
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:17:19.111941+00:00
-- url     : https://prove2.me/theorems/d9271257-460f-5a3b-8b6f-44b9f95a6da3
-- title:
--   Span Q
-- statement:
--   Definitions and structural lemmas for Span Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanQ.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalTwoCocycleOfLocalTateDualityStatement
import Definitions.hex_e5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamentalStatement
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanCyclotomicTwoCocyclesFiniteExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.InvLine
end GlobalTheory.InvLine


