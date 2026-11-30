-- Prove2me | Definitions.hex_8d.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianRestrictionOrthonormalCoords
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianRestrictionOrthonormalCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:37.465523+00:00
-- url     : https://prove2.me/theorems/8d7186c7-e976-5f38-a977-1a8ab733b88d
-- title:
--   Hermitian Restriction Orthonormal Coords
-- statement:
--   Definitions and structural lemmas for Hermitian Restriction Orthonormal Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HermitianRestrictionOrthonormalCoords.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.HermCoords
open scoped MatrixOrder ComplexOrder
end GlobalTheory.CompanionTheory.Ar.HermCoords


