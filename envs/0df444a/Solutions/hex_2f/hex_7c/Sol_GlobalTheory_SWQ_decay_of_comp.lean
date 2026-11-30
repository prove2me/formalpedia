-- Prove2me | solution 1 for GlobalTheory.SWQ.decay_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:39:03.206352+00:00
-- url     : https://prove2.me/submissions/7b045df3-ab38-468f-a2b3-24fc0cc38af0

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
import Theorems.hex_57.hex_35.Thm_GlobalTheory_SWQ_sz_nonneg
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SWQ
theorem _root_.solution {Φ : (Fin N → AF F) → ℂ} (hΦ : Decay Φ) (f : (Fin N → AF F) → (Fin N → AF F))
    (hf : Continuous f) (m : (Fin N → AF F) → ℂ) (hm : Continuous m) (B : ℝ) (hB : ∀ u, ‖m u‖ ≤ B)
    (hK : ∀ K : Set (Fin N → Af F), IsCompact K →
      ∃ K' : Set (Fin N → Af F), IsCompact K' ∧ ∀ u, fin (f u) ∈ K → fin u ∈ K')
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hsz : ∀ u, sz u ≤ A * sz (f u) + C) :
    Decay fun u => m u * Φ (f u) := by
  obtain ⟨hc, ⟨K, hKc, hK0⟩, hd⟩ := hΦ
  refine ⟨hm.mul (hc.comp hf), ?_, fun k => ?_⟩
  · obtain ⟨K', hK'c, hK'⟩ := hK K hKc
    refine ⟨K', hK'c, fun u hu => ?_⟩
    have : fin (f u) ∉ K := fun h => hu (hK' u h)
    show m u * Φ (f u) = 0
    rw [hK0 _ this, mul_zero]
  · obtain ⟨D, hD⟩ := hd k
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    refine ⟨B * (1 + A + C) ^ k * D, fun u => ?_⟩
    have h1 : 1 + sz u ≤ (1 + A + C) * (1 + sz (f u)) := by
      have := hsz u; have := sz_nonneg (f u); nlinarith
    have h2 : (1 + sz u) ^ k ≤ (1 + A + C) ^ k * (1 + sz (f u)) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [sz_nonneg u]) h1 k
    have h3 := hD (f u)
    rw [norm_mul]
    calc ‖m u‖ * ‖Φ (f u)‖ * (1 + sz u) ^ k
        ≤ B * ‖Φ (f u)‖ * ((1 + A + C) ^ k * (1 + sz (f u)) ^ k) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (hB u) (norm_nonneg _)) h2
            (pow_nonneg (by linarith [sz_nonneg u]) _) (mul_nonneg hB0 (norm_nonneg _))
      _ = B * (1 + A + C) ^ k * (‖Φ (f u)‖ * (1 + sz (f u)) ^ k) := by ring
      _ ≤ B * (1 + A + C) ^ k * D :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hB0 (pow_nonneg (by linarith) _))
end GlobalTheory.SWQ
