-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.BasePt.step_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:28:28.010906+00:00
-- url     : https://prove2.me/submissions/2f123fef-9e01-4498-a7a0-a4bfcb7da44d

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_75.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsNonzeroXbOfLeftInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.BasePt
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.BasePt
theorem _root_.solution {Ψ : Type} {p q : ℕ} (K₀ : Type) (t : StepIx Ψ p q)
    (h : ∀ r, blkF Ψ p q K₀ r ≠ some (.inr t)) : (t.2 : ℕ) + 1 = rk Ψ p q t.1 := by
  classical
  obtain ⟨s, a⟩ := t
  rcases s with τ | τ
  · have ha : (a : ℕ) < p := a.2
    by_contra hne
    have hne' : (a : ℕ) + 1 ≠ p := hne
    refine h (τ, ⟨a, by omega⟩) ?_
    have hp : IsProperStep (p + q) p (⟨a, by omega⟩ : Fin (p + q)) :=
      ⟨hne', by show (a : ℕ) + 1 ≠ p + q; intro h'; omega⟩
    rw [blkF, if_pos hp]
    simp [stepOf, ha]
    rfl
  · have ha : (a : ℕ) < q := a.2
    by_contra hne
    have hne' : (a : ℕ) + 1 ≠ q := hne
    refine h (τ, ⟨p + a, by omega⟩) ?_
    have hp : IsProperStep (p + q) p (⟨p + a, by omega⟩ : Fin (p + q)) := by
      constructor
      · show p + (a : ℕ) + 1 ≠ p
        omega
      · show p + (a : ℕ) + 1 ≠ p + q
        omega
    rw [blkF, if_pos hp]
    simp [stepOf]
    rfl
end GlobalTheory.CompanionTheory.Ar.PB.FMX.BasePt
