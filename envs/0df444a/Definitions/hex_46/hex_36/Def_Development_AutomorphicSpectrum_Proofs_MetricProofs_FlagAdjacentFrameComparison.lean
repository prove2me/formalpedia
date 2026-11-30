-- Prove2me | Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:27:04.049946+00:00
-- url     : https://prove2.me/theorems/46363888-67bf-5b1e-a7cc-931b30f20389
-- title:
--   Flag Adjacent Frame Comparison
-- statement:
--   Definitions and structural lemmas for Flag Adjacent Frame Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentFrameComparison.lean

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
section Minors
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
end Minors
section Sums
variable {Ψ : Type} [DecidableEq Ψ] {N j : ℕ}
end Sums
section Fs
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
def cc (M : FlagModel y Ψ N j) (τ : Ψ) (ζ : NonPluckerBlocks M.blk → ℂ) (S : Matrix (Fin N) (Fin N) ℂ) : K → ℂ := fun k =>
  if h : ∀ p, M.blk p ≠ some k then ζ ⟨k, h⟩
  else if h' : ∃ i, M.blk (τ, i) = some k then (detFac j h'.choose S)⁻¹ * ∏ k', ζ k' ^ M.b (τ, h'.choose) k'
  else 1
def zeta (M : FlagModel y Ψ N j) (zb : (Σ k, baseIdx ι M.blk k) → ℂ) (F₁ F₂ : FrameData ι Ψ N M.Ω M.blk) :
    NonPluckerBlocks M.blk → ℂ := fun k => zb ⟨k, F₂.c k⟩ / zb ⟨k, F₁.c k⟩
end Fs
section Norm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
def rFac (j : ℕ) (a : Fin N) (h : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) : ℂ :=
  if (i : ℕ) + 1 = j then (if (a : ℕ) < j then minorIJ h (wIdx N j) (wIdx N j) else 1)
    else minorIJ h (omIdx N j) (omIdx N j)
def baseF (M : FlagModel y Ψ N j) (τ : Ψ) (a : Fin N) (F : FrameData ι Ψ N M.Ω M.blk)
    (zb : (Σ k, baseIdx ι M.blk k) → ℂ) (h : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) : ℂ :=
  if IsProperStep N j i then 1 else valAt M.x (F.υ (τ, i)) zb * rFac j a h i
def eFac (M : FlagModel y Ψ N j) (τ : Ψ) (a : Fin N) (ζ : NonPluckerBlocks M.blk → ℂ) (S : Matrix (Fin N) (Fin N) ℂ)
    (i : Fin N) : ℂ :=
  if IsProperStep N j i then 1 else (∏ k', ζ k' ^ M.b (τ, i) k') * (detFac j i S)⁻¹ * rFac j a S i
end Norm
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move


