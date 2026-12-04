-- Prove2me | Definitions.hex_66.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingNormMeasure
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingNormMeasure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:06:39.50911+00:00
-- url     : https://prove2.me/theorems/6672f4a8-6472-5b98-a30b-88f508ae99b7
-- title:
--   Local Unit Scaling Norm Measure
-- statement:
--   Definitions and structural lemmas for Local Unit Scaling Norm Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnitScalingNormMeasure.lean

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.ContentScale
section Ring
open scoped Pointwise
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [MeasurableSpace A] [BorelSpace A]
end Ring
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.ContentScale
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.ContentScale
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.ContentScale


