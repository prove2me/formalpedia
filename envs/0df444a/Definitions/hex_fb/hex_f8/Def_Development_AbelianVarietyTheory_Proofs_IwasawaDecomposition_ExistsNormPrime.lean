-- Prove2me | Definitions.hex_fb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormPrime
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:12:51.71616+00:00
-- url     : https://prove2.me/theorems/fbf8296d-aa89-4202-b6ce-bc9bb65f1b45
-- title:
--   Exists Norm Prime
-- statement:
--   Definitions and structural lemmas for Exists Norm Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormPrime.lean

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_f2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyRayDataOfNeZero
import Definitions.hex_0c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfinitelyManyPrimesInRayClass
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Mem.LevelPrime
section Quadratic
open NumberField IsDedekindDomain GlobalTheory.Mem Complex
open scoped ComplexOrder
end Quadratic
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
variable {R : Ranks}
end GlobalTheory.Mem.LevelPrime


