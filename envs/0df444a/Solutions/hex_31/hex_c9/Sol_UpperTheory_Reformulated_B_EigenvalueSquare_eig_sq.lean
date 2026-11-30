-- Prove2me | solution 1 for UpperTheory.Reformulated.B.EigenvalueSquare.eig_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:30:47.144348+00:00
-- url     : https://prove2.me/submissions/167b6a2e-99e3-416d-8bec-4693fdcef639

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenvalueSquare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.EigenvalueSquare
theorem _root_.solution :
    ∀ {A : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) ℂ},
    Star.star A * A = (1 : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) ℂ) →
      ∀ (r : ℝ), Polynomial.eval (↑r : ℂ) A.charpoly = (0 : ℂ) → r ^ (2 : ℕ) = (1 : ℝ) := by
  intro A hA r hr
  rw [Matrix.eval_charpoly] at hr
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  have hAv : A.mulVec v = (r : ℂ) • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hz
    rw [← hz]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have h1 : star (A.mulVec v) ⬝ᵥ A.mulVec v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, hA, Matrix.one_mulVec]
  have h2 : star v ⬝ᵥ v ≠ 0 := by
    open ComplexOrder in
    exact fun h => hv (dotProduct_star_self_eq_zero.mp h)
  rw [hAv, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at h1
  have h3 : star (r : ℂ) * (r : ℂ) = 1 := mul_right_cancel₀ h2 (by rw [h1, one_mul])
  rw [Complex.star_def, Complex.conj_ofReal] at h3
  have h4 : r * r = 1 := by exact_mod_cast h3
  rw [sq, h4]
end UpperTheory.Reformulated.B.EigenvalueSquare
