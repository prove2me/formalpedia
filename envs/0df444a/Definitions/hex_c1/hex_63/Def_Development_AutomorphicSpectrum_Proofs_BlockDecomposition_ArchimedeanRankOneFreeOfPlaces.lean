-- Prove2me | Definitions.hex_c1.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRankOneFreeOfPlaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRankOneFreeOfPlaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:02:17.686288+00:00
-- url     : https://prove2.me/theorems/c1632713-e927-5222-96c8-844271eb07f8
-- title:
--   Archimedean Rank One Free Of Places
-- statement:
--   Definitions and structural lemmas for Archimedean Rank One Free Of Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanRankOneFreeOfPlaces.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_3c.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoreR
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_f4.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexCoordinatesExistAtInfinity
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Inf0 GlobalTheory.CompanionTheory.SW.BB
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.Inf0.FreeVec
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.CoordCM
end GlobalTheory.CompanionTheory.WeilSiegel.Inf0.FreeVec


