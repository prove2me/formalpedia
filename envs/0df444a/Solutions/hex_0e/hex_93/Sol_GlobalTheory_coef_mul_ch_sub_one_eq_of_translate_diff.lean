-- Prove2me | solution 1 for GlobalTheory.coef_mul_ch_sub_one_eq_of_translate_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:31:48.460847+00:00
-- url     : https://prove2.me/submissions/8c26f503-3806-405a-a1db-0c8399e76efd

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceHolomorphic
import Theorems.hex_ce.hex_98.Thm_GlobalTheory_integral_translate_sub_mul_char_of_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (f₁ f₂ : Pt E g → ℂ)
    (w₁ w₂ : E → Fin g → ℂ) (hU : IsOpen U) (hf₁ : DifferentiableOn ℂ f₁ (cov U g))
    (hf₂ : DifferentiableOn ℂ f₂ (cov U g))
    (hp₁ : ∀ P ∈ cov U g, ∀ i : Fin g, f₁ (P.1, P.2 + Pi.single i 1) = f₁ P)
    (hp₂ : ∀ P ∈ cov U g, ∀ i : Fin g, f₂ (P.1, P.2 + Pi.single i 1) = f₂ P)
    (h : ∀ P ∈ cov U g, f₁ (P.1, P.2 + w₂ P.1) - f₁ P = f₂ (P.1, P.2 + w₁ P.1) - f₂ P) :
    ∀ b ∈ U, ∀ n : Fin g → ℤ, coef f₁ n b * (ch n (w₂ b) - 1) = coef f₂ n b * (ch n (w₁ b) - 1) := by
  intro b hb n
  rw [← integral_translate_sub_mul_char_of_periodic f₁ hU hf₁ hp₁ hb n (w₂ b),
    ← integral_translate_sub_mul_char_of_periodic f₂ hU hf₂ hp₂ hb n (w₁ b)]
  congr 1
  funext x
  rw [h (b, fun i => (x i : ℂ)) ⟨hb, Set.mem_univ _⟩]
end GlobalTheory
