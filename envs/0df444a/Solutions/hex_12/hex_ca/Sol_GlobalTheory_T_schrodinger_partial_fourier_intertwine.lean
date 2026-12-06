-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_partial_fourier_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:30:38.830732+00:00
-- url     : https://prove2.me/submissions/ec5ace11-076a-4860-ba07-9162ef9f909e

import Mathlib
import Definitions.hex_06.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPartialFourierIntertwine
import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_ec.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPartialFourierIntertwineStatement
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_64.hex_eb.Thm_GlobalTheory_SchrPairing_exists_multiplier


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ (Λ₁ Λ₂ : U →L[ℝ] V) (φ : SchwartzMap U ℂ) (f₀ : SchwartzMap V ℂ),
    ∃ f : SchwartzMap V ℂ, ∀ (ℓ : SchwartzMap V ℂ →L[ℂ] ℂ) (ξ : U),
      (∀ (s : U) (g : SchwartzMap V ℂ), ⇑g = GlobalTheory.ArchUniq.schrF P (Λ₁ s, Λ₂ s) ⇑f₀ →
        ℓ g = Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ s ξ : ℝ) : ℂ)) * ℓ f₀) →
      ℓ f = φ ξ * ℓ f₀ := by
  first | exact @GlobalTheory.SchrPairing.exists_multiplier | exact GlobalTheory.SchrPairing.exists_multiplier | (intros; apply GlobalTheory.SchrPairing.exists_multiplier <;> assumption)
end _root_.GlobalTheory.T
