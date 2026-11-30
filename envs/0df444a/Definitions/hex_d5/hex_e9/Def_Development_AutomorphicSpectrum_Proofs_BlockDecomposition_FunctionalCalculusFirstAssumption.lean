-- Prove2me | Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:55:36.069334+00:00
-- url     : https://prove2.me/theorems/d5e98710-9a74-547f-9efe-9b5b4060cee3
-- title:
--   Functional Calculus First Assumption
-- statement:
--   Definitions and structural lemmas for Functional Calculus First Assumption, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
section Rw
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Rw
section Calc
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {μ}
variable {Ω : Msob μ V →ₗ[ℂ] Msob μ V} {T : Lp V 2 μ →L[ℂ] Lp V 2 μ} [CompleteSpace V]
end Calc
end GlobalTheory.CompanionTheory.WaveFc.Asm
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
section Sec
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
def kk (k : Matrix.unitaryGroup (Fin n) ℂ) : G n := Unitary.toUnits k
end Sec
section Bop
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def Bop (f : Mat n → V) : Mat n → V := f + Om (Om f)
def Bn (f : Mat n → V) (N : ℕ) : Mat n → V := Nat.rec f (fun _ g => Bop g) N
end Bop
section Fn
def rf (y : ℝ) : ℂ := (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)
end Fn
section Steps
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {Ω : Msob μ V →ₗ[ℂ] Msob μ V} {T : Lp V 2 μ →L[ℂ] Lp V 2 μ}
end Steps
end GlobalTheory.CompanionTheory.WaveFc.Asm
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
section Main
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
end Main
end GlobalTheory.CompanionTheory.WaveFc.Asm


