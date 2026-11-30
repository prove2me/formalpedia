-- Prove2me | Definitions.hex_f3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletionEmbeddingsSingleFrobeniusOrbitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletionEmbeddingsSingleFrobeniusOrbitStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:05:59.815736+00:00
-- url     : https://prove2.me/theorems/f32cabd4-8f70-57ed-9f28-6fb14e679613
-- title:
--   Completion Embeddings Single Frobenius Orbit Statement
-- statement:
--   Definitions and structural lemmas for Completion Embeddings Single Frobenius Orbit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompletionEmbeddingsSingleFrobeniusOrbitStatement.lean

import Mathlib
import Definitions.hex_a3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletionEmbeddingsSingleFrobeniusOrbit
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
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


