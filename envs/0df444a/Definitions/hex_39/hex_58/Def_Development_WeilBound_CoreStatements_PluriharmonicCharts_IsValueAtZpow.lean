-- Prove2me | Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:34:21.976154+00:00
-- url     : https://prove2.me/theorems/39584b3a-937a-58f5-8a76-ee075dadfe81
-- title:
--   Is Value At Zpow
-- statement:
--   Definitions and structural lemmas for Is Value At Zpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsValueAtZpow.lean

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
namespace PositivityTheory.Xgp.c_bm_exists_hom
section Val
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}
end Val
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
def Rel (Gr : FrameData ι Ψ N M.Ω M.blk → Ψ → ((Σ k, baseIdx ι M.blk k) → ℂ) → Matrix (Fin N) (Fin N) ℂ → Prop)
    (p : Ψ × Fin N) (z : (Σ k, ι k) → ℂ) (r : ℝ) : Prop :=
  ∃ F G, Gr F p.1 (basePart M.blk z) G ∧ ∃ h : Matrix (Fin N) (Fin N) ℂ, IsBlockDiag j h ∧ h.det ≠ 0 ∧ ∃ t : ℝ,
    ((∃ k a, M.blk p = some k ∧ a ≠ 0 ∧ (∀ m : ι k, z ⟨k, m⟩ =
        a * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) (basePart M.blk z) * minorIJ h I (stepCols N j p.2)) ∧ t = Real.log ‖a‖) ∨
      (M.blk p = none ∧ t = -Real.log ‖valAt M.x (F.υ p) (basePart M.blk z)‖)) ∧
    r = t + blockPot j p.2 G h - ∑ k', (M.b p k' : ℝ) * Real.log ‖basePart M.blk z ⟨k', F.c k'⟩‖
variable {M}
variable {Gr : FrameData ι Ψ N M.Ω M.blk → Ψ → ((Σ k, baseIdx ι M.blk k) → ℂ) → Matrix (Fin N) (Fin N) ℂ → Prop}
end PositivityTheory.Xgp.c_bm_exists_hom


