-- Prove2me | Definitions.hex_82.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralUnramified
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralUnramified
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:06:42.960113+00:00
-- url     : https://prove2.me/theorems/823cdf99-0108-519d-8f17-f58072d89738
-- title:
--   Quadratic Basis Integral Unramified
-- statement:
--   Definitions and structural lemmas for Quadratic Basis Integral Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralUnramified.lean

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
namespace GlobalTheory.CompanionTheory.SW.QuadField
section Val
variable {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ)))
variable {D : K}
end Val
section Quad
open GlobalTheory.CompanionTheory.SW.GoodRing
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  (w : Valuation K (WithZero (Multiplicative ℤ))) (B : Module.Basis (Fin 2) K A) {D : K}
variable {ϖ : K}
end Quad
section Place
variable {F : Type} [Field F] [NumberField F]
end Place
end GlobalTheory.CompanionTheory.SW.QuadField


