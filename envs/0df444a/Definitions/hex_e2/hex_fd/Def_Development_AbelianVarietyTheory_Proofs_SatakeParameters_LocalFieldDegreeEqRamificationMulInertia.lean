-- Prove2me | Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertia
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertia
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:53:27.305156+00:00
-- url     : https://prove2.me/theorems/e2fd0f7a-8b69-4530-8809-3389c7034238
-- title:
--   Local Field Degree Eq Ramification Mul Inertia
-- statement:
--   Definitions and structural lemmas for Local Field Degree Eq Ramification Mul Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalFieldDegreeEqRamificationMulInertia.lean

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicAlgClFiniteDenseEqAdjoinStatement
import Definitions.hex_cc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbeddingStatement
import Definitions.hex_38.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroupStatement
import Definitions.hex_9e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardDecompositionGroupEqLocalDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
namespace GlobalTheory
end GlobalTheory


