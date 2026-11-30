-- Prove2me | solution 1 for GlobalTheory.NeedB.KumLemma.kum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:59.505927+00:00
-- url     : https://prove2.me/submissions/e5046aac-90f0-4bb4-9e52-8e0b7f361769

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
import Theorems.hex_7f.hex_45.Thm_GlobalTheory_NeedB_KumLemma_pow_val_add
import Theorems.hex_a7.hex_7e.Thm_GlobalTheory_NeedB_KumLemma_kum_spec
import Theorems.hex_73.hex_9e.Thm_GlobalTheory_NeedB_KumLemma_kum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.KumLemma
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
namespace GlobalTheory.NeedB.KumLemma
theorem _root_.solution {N : ℕ} [NeZero N] {ζ θ : Ω} (hζ : IsPrimitiveRoot ζ N) (hfix : ∀ g : Ω ≃ₐ[K] Ω, g ζ = ζ)
    (hθ : θ ≠ 0) (hN : θ ^ N ∈ Set.range (algebraMap K Ω)) (g h : Ω ≃ₐ[K] Ω) :
    kum (N := N) ζ θ (g * h) = kum ζ θ g + kum ζ θ h := by
  apply kum_eq hζ hθ hN
  rw [AlgEquiv.mul_apply, kum_spec hζ hθ hN h, map_mul, map_pow, hfix, kum_spec hζ hθ hN g,
    add_comm, pow_val_add hζ]
  ring
end GlobalTheory.NeedB.KumLemma
