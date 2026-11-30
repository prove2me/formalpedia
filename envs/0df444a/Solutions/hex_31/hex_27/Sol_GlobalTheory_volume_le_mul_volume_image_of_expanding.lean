-- Prove2me | solution 1 for GlobalTheory.volume_le_mul_volume_image_of_expanding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T23:43:56.486204+00:00
-- url     : https://prove2.me/submissions/c4c7f3db-acbf-44d3-9e2e-7de396275fe3

import Mathlib
import Definitions.hex_43.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeOfExpanding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (N : ℕ) (S : Set (Fin N → ℝ)) (K : ℝ)
    (f : (Fin N → ℝ) → (Fin N → ℝ)) (hK : 0 ≤ K)
    (hf : ∀ t ∈ S, ∀ t' ∈ S, ‖t - t'‖ ≤ K * ‖f t - f t'‖) :
    volume S ≤ ENNReal.ofReal (K ^ N) * volume (f '' S) := by
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have := hf a ha b hb
    rw [hab, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hg : ∀ a ∈ S, Function.invFunOn f S (f a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
  have hlip : LipschitzOnWith K.toNNReal (Function.invFunOn f S) (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hg a ha, hg b hb, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK]
    exact hf a ha b hb
  have himg : Function.invFunOn f S '' (f '' S) = S := hinj.invFunOn_image subset_rfl
  have h := hlip.hausdorffMeasure_image_le (d := (Fintype.card (Fin N) : ℝ)) (by positivity)
  rw [himg, hausdorffMeasure_pi_real, Fintype.card_fin, ENNReal.rpow_natCast] at h
  rw [ENNReal.ofReal_pow hK]
  exact h
end GlobalTheory
