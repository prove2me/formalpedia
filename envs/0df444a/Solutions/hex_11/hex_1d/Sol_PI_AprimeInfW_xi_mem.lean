-- Prove2me | solution 1 for PI.AprimeInfW.xi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:13.100296+00:00
-- url     : https://prove2.me/submissions/f2e92a45-b8d8-46d4-a79b-029992bc5a55

import Mathlib
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
import Theorems.hex_70.hex_80.Thm_PI_AprimeInfW_sgn_mul_self
import Theorems.hex_2e.hex_0e.Thm_PI_AprimeInfW_star_sgn
import Theorems.hex_16.hex_1b.Thm_P2M_PI_AprimeInfW_star_I__6718319e5150
import Theorems.hex_fe.hex_21.Thm_PI_AprimeInfW_lie_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
variable {n k m : ℕ} (ε : Fin n → Bool) (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S})
  (eU : Fin m ≃ {i // i ∉ S}) {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
namespace PI.AprimeInfW
theorem _root_.solution (hH : ∀ t, (H t)ᴴ = H t) (z) :
    (xiF ε S eS eU H z)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * xiF ε S eS eU H z = 0 ∧
      ∀ i ∈ S, ∀ j ∈ S, xiF ε S eS eU H z i j = 0 := by
  refine ⟨?_, fun i hi j hj => by simp [xiF, hi, hj]⟩
  have hHe : ∀ a b, star (H z.2 b a) = H z.2 a b := fun a b => by
    have h := congrFun (congrFun (hH z.2) a) b
    rwa [Matrix.conjTranspose_apply] at h
  ext i j
  rw [lie_apply, Matrix.zero_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [xiF, hi, hj]
  · simp only [xiF, dif_pos hi, dif_neg hj, star_mul', star_neg, star_star, star_sgn]
    linear_combination (-(sgn ε i) * (r2 * cpx z.1 (eS.symm ⟨i, hi⟩) (eU.symm ⟨j, hj⟩))) * sgn_mul_self ε j
  · simp only [xiF, dif_pos hj, dif_neg hi, star_mul']
    linear_combination (-(sgn ε j) * (star r2 * star (cpx z.1 (eS.symm ⟨j, hj⟩) (eU.symm ⟨i, hi⟩)))) * sgn_mul_self ε i
  · simp only [xiF, dif_neg hi, dif_neg hj, star_mul', star_sgn, star_I', hHe]
    linear_combination (Complex.I * (H z.2 (eU.symm ⟨i, hi⟩) (eU.symm ⟨j, hj⟩))) * sgn_mul_self ε i - (Complex.I * (H z.2 (eU.symm ⟨i, hi⟩) (eU.symm ⟨j, hj⟩))) * sgn_mul_self ε j
end PI.AprimeInfW
