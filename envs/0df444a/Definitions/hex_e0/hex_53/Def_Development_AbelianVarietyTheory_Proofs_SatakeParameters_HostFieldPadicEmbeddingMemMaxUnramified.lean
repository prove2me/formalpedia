-- Prove2me | Definitions.hex_e0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostFieldPadicEmbeddingMemMaxUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostFieldPadicEmbeddingMemMaxUnramified
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:48:33.949132+00:00
-- url     : https://prove2.me/theorems/e053b46b-87c3-5fe4-b899-6880b3f0ccf7
-- title:
--   Host Field Padic Embedding Mem Max Unramified
-- statement:
--   Definitions and structural lemmas for Host Field Padic Embedding Mem Max Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HostFieldPadicEmbeddingMemMaxUnramified.lean

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SqrtNegPrimeMemKur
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
namespace GlobalTheory.HostKur
end GlobalTheory.HostKur


