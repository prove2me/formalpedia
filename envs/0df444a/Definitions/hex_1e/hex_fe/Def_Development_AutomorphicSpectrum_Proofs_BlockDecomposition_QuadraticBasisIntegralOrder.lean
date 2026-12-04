-- Prove2me | Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:06:16.605578+00:00
-- url     : https://prove2.me/theorems/1efe89a7-9ab5-5bb2-9290-bbf325c560f9
-- title:
--   Quadratic Basis Integral Order
-- statement:
--   Definitions and structural lemmas for Quadratic Basis Integral Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralOrder.lean

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace GlobalTheory.CompanionTheory.SW.SplitIdeals
section Abs
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
noncomputable def br (δ : A) (e a b : K) : A :=
  algebraMap K A ((a + b) / 2) + algebraMap K A ((a - b) / (2 * e)) * δ
end Abs
section Place
open GlobalTheory.CompanionTheory.SW.GoodRing
end Place
end GlobalTheory.CompanionTheory.SW.SplitIdeals


