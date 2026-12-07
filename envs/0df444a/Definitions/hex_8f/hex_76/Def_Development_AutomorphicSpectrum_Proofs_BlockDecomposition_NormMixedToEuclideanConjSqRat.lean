-- Prove2me | Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:11:43.010186+00:00
-- url     : https://prove2.me/theorems/8f76f13d-cc46-5973-b2d4-a10e8018d365
-- title:
--   Norm Mixed To Euclidean Conj Sq Rat
-- statement:
--   Definitions and structural lemmas for Norm Mixed To Euclidean Conj Sq Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMixedToEuclideanConjSqRat.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.RSFT.GaussPlane
section Helpers
open NumberField.mixedEmbedding
open scoped FourierTransform RealInnerProductSpace
instance isEmpty_complexPlaces : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mpr w.2 (by
    rw [Subsingleton.elim w.1 Rat.infinitePlace]; exact Rat.isReal_infinitePlace)⟩
end Helpers
end GlobalTheory.CompanionTheory.RSFT.GaussPlane


