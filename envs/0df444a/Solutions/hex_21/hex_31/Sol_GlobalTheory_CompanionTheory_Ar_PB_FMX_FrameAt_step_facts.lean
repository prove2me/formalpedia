-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.step_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:38.686812+00:00
-- url     : https://prove2.me/submissions/78da7aae-8438-40bf-9aaf-6f803c7bffe3

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_a4.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_mem_omIdx_iff
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_PB_mem_wIdx_iff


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
omit [Fintype Ψ]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution (r : Ψ × Fin (p + q)) (s : Ψ ⊕ Ψ) (i₀ : Fin (rk Ψ p q s)) (hi : (i₀ : ℕ) = 0)
    (hst : stepOf Ψ p q r = ⟨s, i₀⟩) :
    stepCols (p + q) p r.2 = {posOf p q s i₀} ∧
      (∀ b, posOf p q s b ∈ if (r.2 : ℕ) + 1 ≤ p then wIdx (p + q) p else omIdx (p + q) p) ∧
      ∀ a b, ((posOf p q s a : ℕ) < p + q - p ↔ (posOf p q s b : ℕ) < p + q - p) := by
  unfold stepOf at hst
  split_ifs at hst with hl
  · cases hst
    have hi' : (r.2 : ℕ) = 0 := hi
    refine ⟨?_, fun b => ?_, fun a b => ?_⟩
    · ext a
      simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [if_pos (by omega)]
      constructor
      · rintro ⟨h1, h2⟩
        refine Fin.ext ?_
        show (a : ℕ) = q + (r.2 : ℕ)
        omega
      · rintro rfl
        show p + q - p ≤ q + (r.2 : ℕ) ∧ q + (r.2 : ℕ) < p + q - p + ((r.2 : ℕ) + 1)
        omega
    · rw [if_pos (by omega)]
      exact (mem_wIdx_iff p q _).2 ⟨b, rfl⟩
    · show q + (a : ℕ) < p + q - p ↔ q + (b : ℕ) < p + q - p
      omega
  · cases hst
    have hi' : (r.2 : ℕ) - p = 0 := hi
    refine ⟨?_, fun b => ?_, fun a b => ?_⟩
    · ext a
      simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [if_neg (by omega)]
      constructor
      · intro h1
        refine Fin.ext ?_
        show (a : ℕ) = (r.2 : ℕ) - p
        omega
      · rintro rfl
        show (r.2 : ℕ) - p < (r.2 : ℕ) + 1 - p
        omega
    · rw [if_neg (by omega)]
      exact (mem_omIdx_iff p q _).2 ⟨b, rfl⟩
    · have ha := a.2
      have hb := b.2
      have ha' : (a : ℕ) < q := ha
      have hb' : (b : ℕ) < q := hb
      show (a : ℕ) < p + q - p ↔ (b : ℕ) < p + q - p
      omega
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
