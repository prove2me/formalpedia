-- Prove2me | Definitions.hex_a1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCMRingUnmixed
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCMRingUnmixed
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:12:31.785695+00:00
-- url     : https://prove2.me/theorems/a1b15978-8ad0-406b-bb10-b937e62c7ebe
-- title:
--   St CMRing Unmixed
-- statement:
--   Definitions and structural lemmas for St CMRing Unmixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StCMRingUnmixed.lean

import Mathlib
import Definitions.hex_ea.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTransverseObjects
import Definitions.hex_f5.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCMLengthParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
def CMRingUnmixed.Statement : Prop :=
  ∀ (A : Type) [CommRing A] [IsCohenMacaulayLocalRing A],
    ∀ p ∈ associatedPrimes A A, p ∈ minimalPrimes A ∧ ringKrullDim (A ⧸ p) = ringKrullDim A
end GroundTheory.Heights₂.Heights


