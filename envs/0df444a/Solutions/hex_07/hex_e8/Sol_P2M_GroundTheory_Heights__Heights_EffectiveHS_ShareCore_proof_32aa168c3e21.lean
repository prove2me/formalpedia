-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ShareCore_proof_32aa168c3e21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:07:29.491131+00:00
-- url     : https://prove2.me/submissions/38b328d4-3c32-4815-bbe5-70110f133e74

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Theorems.hex_7e.hex_46.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_continuous_a45416bcb04d
import Theorems.hex_31.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_mul_839ff0f5ebd3
import Theorems.hex_be.hex_99.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_pow_4669350e8482
import Theorems.hex_23.hex_87.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_mul_eq_zero_29f958a0b3f2
import Theorems.hex_13.hex_29.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_eventually_norm_le_of_continuous_6401a35db4a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace ShareCore
theorem _root_.solution (hNorm : NormLemma.Statement) : ShareCore.Statement := by
  intro n MS _ _ _ _ De z δ f θ τ C e a hDe hcov hf hθ hτ hθ0 hτ0 hbound hord
  have hτa : HolomorphicAlong z (fun p => τ p ^ a) := hτ.pow a
  have hg : HolomorphicAlong z (fun p => θ p * τ p ^ a) := hθ.mul hτa
  have hg0 : (fun p => θ p * τ p ^ a) ≠ 0 := by
    intro H
    have h0 : (fun p => τ p ^ a) = 0 :=
      hθ.eq_zero_of_mul_eq_zero hτa (fun p => congrFun H p) hθ0
    exact hτ0 (funext fun p => eq_zero_of_pow_eq_zero (congrFun h0 p))
  have hu : HolomorphicAlong z (fun p => f p * θ p * τ p ^ a) := (hf.mul hθ).mul hτa
  have horder : ∀ p, z p = 0 → OrderGT z (fun p => f p * θ p * τ p ^ a) p e := by
    intro p hp
    obtain ⟨Cf, hCf⟩ := hord p hp
    refine ⟨Cf * ((‖θ p‖ + 1) * (‖τ p‖ + 1) ^ a), ?_⟩
    filter_upwards [hCf, eventually_norm_le_of_continuous hθ.continuous p,
      eventually_norm_le_of_continuous hτ.continuous p] with q hq1 hq2 hq3
    rw [norm_mul, norm_mul, norm_pow]
    have hr : 0 ≤ Cf * Real.sqrt (normSq (z q - z p)) ^ (e + 1) := (norm_nonneg _).trans hq1
    calc ‖f q‖ * ‖θ q‖ * ‖τ q‖ ^ a
        ≤ (Cf * Real.sqrt (normSq (z q - z p)) ^ (e + 1)) * (‖θ p‖ + 1) * (‖τ p‖ + 1) ^ a := by
          gcongr
      _ = Cf * ((‖θ p‖ + 1) * (‖τ p‖ + 1) ^ a) * Real.sqrt (normSq (z q - z p)) ^ (e + 1) := by
          ring
  have hu0 := hNorm n MS De z δ _ C e hDe hcov hu hbound horder
  exact hg.eq_zero_of_mul_eq_zero hf (fun p => by
    have := congrFun hu0 p
    simp only [Pi.zero_apply] at this
    linear_combination this) hg0
end ShareCore
end GroundTheory.Heights₂.Heights.EffectiveHS
