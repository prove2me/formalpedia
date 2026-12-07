-- Prove2me | Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:04.948285+00:00
-- url     : https://prove2.me/theorems/94ed880d-f9b1-5956-83dc-e8c2483ce84a
-- title:
--   Complex Matrix Majorant Integrable
-- statement:
--   Definitions and structural lemmas for Complex Matrix Majorant Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealGammaLimits/ComplexMatrixMajorantIntegrable.lean

import Definitions.hex_e4.hex_fd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_Z2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex
namespace Ad3.LR.C
def prI (k : ℕ) (Φ : Sw) (δ : Bool) (s : ℂ) (p : ℝˣ × M22) : ℂ :=
  Wm k (d2 p.1 * (Matrix.of p.2)⁻¹) * inn Φ 1 (Matrix.of p.2) * sg (Matrix.of p.2).det *
    ((|(Matrix.of p.2).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * chR δ (s - 1 / 2) p.1
def PrimPt : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Φ : Sw) (a : ℝˣ),
  sec k Φ (dg a 1 1) = ((|(a : ℝ)| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
    ∫ h : M22, Wm k (d2 a * (Matrix.of h)⁻¹) * inn Φ 1 (Matrix.of h) * sg (Matrix.of h).det *
      ((|(Matrix.of h).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
def PrimInt : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Φ : Sw) (δ : Bool) (s : ℂ), 0 < s.re → s.re < 1 →
  Integrable (prI k Φ δ s) (mulR.prod volume)
def Prim : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Φ : Sw) (δ : Bool) (s : ℂ), 0 < s.re → s.re < 1 →
  ∫ a, sec k Φ (dg a 1 1) * chR δ (s - 1) a ∂mulR =
    ∫ h : M22, inn Φ 1 (Matrix.of h) * sg (Matrix.of h).det *
      ((|(Matrix.of h).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * z2 k δ s (Matrix.of h)⁻¹
def AbsoluteZetaIntegralBound : Prop := ∀ (k : ℕ), 3 ≤ k → ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ C : ℝ, ∀ g : Matrix (Fin 2) (Fin 2) ℝ, g.det ≠ 0 →
  Integrable (fun a : ℝˣ => ‖Wm k (d2 a * g)‖ * |(a : ℝ)| ^ (σ - 1 / 2)) mulR ∧
  ∫ a : ℝˣ, ‖Wm k (d2 a * g)‖ * |(a : ℝ)| ^ (σ - 1 / 2) ∂mulR =
    C * |g.det| ^ (1 / 2 - σ) * (g 1 0 ^ 2 + g 1 1 ^ 2) ^ ((2 * σ - 1) / 2)
def ComplexMatrixMajorantIntegrable : Prop := ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  Integrable (fun h : M22 => |(Matrix.of h).det| ^ (-1 - σ) * (h 0 0 ^ 2 + h 1 0 ^ 2) ^ ((2 * σ - 1) / 2) /
    ((1 + ‖h‖) ^ N * (1 + (h 0 0 ^ 2 + h 1 0 ^ 2) ^ ((1 : ℝ) / 2) / |(Matrix.of h).det|) ^ N))
end Ad3.LR.C


