-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.eq_fullW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:03.73962+00:00
-- url     : https://prove2.me/submissions/e5f700dd-32ad-43e6-9429-19d73c3c5f5c

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
omit [Fintype Ψ] [Fintype K₀]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution (t : StepIx Ψ p q) (hk : ∀ r, blkF Ψ p q K₀ r ≠ some (.inr t)) (τ : Ψ) (hp : 0 < p) :
    (⟨.inr t, hk⟩ : NonPluckerBlocks (blkF Ψ p q K₀)) = fullW τ hp ↔ t.1 = .inl τ ∧ (t.2 : ℕ) + 1 = p := by
  constructor
  · intro e
    have e1 := Sum.inr_injective (congrArg Subtype.val e)
    rw [e1]
    exact ⟨rfl, by show p - 1 + 1 = p; omega⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨s, i⟩ := t
    obtain rfl : s = .inl τ := h1
    refine Subtype.ext (congrArg Sum.inr (congrArg (Sigma.mk _) (Fin.ext ?_)))
    show (i : ℕ) = p - 1
    have : (i : ℕ) + 1 = p := h2
    omega
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
