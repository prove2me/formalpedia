-- Prove2me | Definitions.hex_7c.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitivePointwiseComplex
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitivePointwiseComplex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:52.105352+00:00
-- url     : https://prove2.me/theorems/7c8f8cd8-1748-5ff1-b8f2-1dfd87a34ab8
-- title:
--   Primitive Pointwise Complex
-- statement:
--   Definitions and structural lemmas for Primitive Pointwise Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitivePointwiseComplex.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
namespace GlobalTheory.CompanionTheory.SecTorusC
def sc (c : ℂ) : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) :=
  LinearMap.pi fun i => (if i = 0 then (Algebra.lmul ℝ ℂ c : ℂ →ₗ[ℝ] ℂ) else LinearMap.id).comp (LinearMap.proj i)
def rc (c : ℂ) : M22 →ₗ[ℝ] M22 := LinearMap.pi fun i => (sc c).comp (LinearMap.proj i)
end GlobalTheory.CompanionTheory.SecTorusC


