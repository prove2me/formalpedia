-- Prove2me | Definitions.hex_44.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderTwoPrimesAlmostAll
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderTwoPrimesAlmostAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:54:15.708491+00:00
-- url     : https://prove2.me/theorems/44b81fe1-d874-5db8-82e3-a939c162d868
-- title:
--   Local Order Two Primes Almost All
-- statement:
--   Definitions and structural lemmas for Local Order Two Primes Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderTwoPrimesAlmostAll.lean

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
namespace GlobalTheory.CompanionTheory.SW.QuadMaxIdeal
section Quad
variable {R O : Type} [CommRing R] [CommRing O] [IsLocalRing R] (ι : R →+* O) (δ : O) (D : R)
end Quad
section Place
open GlobalTheory.CompanionTheory.SW.GoodRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end Place
end GlobalTheory.CompanionTheory.SW.QuadMaxIdeal


