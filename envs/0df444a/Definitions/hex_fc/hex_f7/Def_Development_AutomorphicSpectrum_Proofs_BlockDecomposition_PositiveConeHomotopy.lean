-- Prove2me | Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:27.048045+00:00
-- url     : https://prove2.me/theorems/fcf7ffc3-b43b-522a-9ae4-69e277ccd69a
-- title:
--   Positive Cone Homotopy
-- statement:
--   Definitions and structural lemmas for Positive Cone Homotopy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
section Analytic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
def trC : (V →L[ℂ] V) →ₗ[ℂ] ℂ := (LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)
def trL : (V →L[ℂ] V) →L[ℝ] ℂ :=
  haveI : FiniteDimensional ℂ (V →L[ℂ] V) :=
    Module.Finite.equiv (LinearMap.toContinuousLinearMap : (V →ₗ[ℂ] V) ≃ₗ[ℂ] V →L[ℂ] V)
  (LinearMap.toContinuousLinearMap (trC (V := V))).restrictScalars ℝ
def path (o : I → ℝ) (s : ℝ) (v : I → ℝ) : (I → ℝ) × (I → ℝ) := (s • v + (1 - s) • o, v)
end Analytic
end GlobalTheory.CompanionTheory.SuperHomot


