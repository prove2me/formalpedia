-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_norm_eval__le_of_norm_eq_one_2019cc684d41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:14.155236+00:00
-- url     : https://prove2.me/submissions/d7eab495-c0f3-4104-ade7-6c4aca3e8a29

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {s : ℕ} (q : MvPolynomial (Fin s) ℚ) (z : Fin s → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) :
    ‖eval₂ (algebraMap ℚ ℂ) z q‖ ≤ ∑ μ ∈ q.support, |((q.coeff μ : ℚ) : ℝ)| := by
  rw [eval₂_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [norm_mul, norm_prod]
  have h1 : ∏ i ∈ μ.support, ‖z i ^ μ i‖ = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, hz, one_pow]
  rw [h1, mul_one, eq_ratCast, Complex.norm_ratCast]
end GroundTheory.Heights₂.Heights
