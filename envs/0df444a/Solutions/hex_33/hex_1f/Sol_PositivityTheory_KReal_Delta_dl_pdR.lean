-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_pdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:18:18.986762+00:00
-- url     : https://prove2.me/submissions/7fa51637-e201-48e1-ac94-c365521a7181

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_18.hex_a0.Thm_PositivityTheory_KReal_Delta_derR
import Theorems.hex_65.hex_ca.Thm_PositivityTheory_KReal_Delta_dl_XL
import Theorems.hex_58.hex_e8.Thm_PositivityTheory_KReal_Delta_dl_XR
import Theorems.hex_3c.hex_e1.Thm_PositivityTheory_KReal_Delta_dl_C
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
namespace PositivityTheory.KReal
namespace Delta
section Gen
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
end Gen
variable {p q r s : ℕ}
private theorem dl_pderiv_inr_X_eq_lTensor (a : Ix p q) (k : Fin s) (i : Ln p q r s) :
    dl p q r s (pderiv (a, Sum.inr k) (X i)) =
      (pderiv ((a, Sum.inr k) : Ln p q 0 s)).toLinearMap.lTensor _ (dl p q r s (X i)) := by
  obtain ⟨b, m | m⟩ := i
  · rw [dl_XL, LinearMap.lTensor_tmul]
    simp [pderiv_X, Pi.single_apply]
  · rw [dl_XR, LinearMap.lTensor_tmul]
    by_cases h : b = a ∧ m = k
    · obtain ⟨rfl, rfl⟩ := h
      simp [Algebra.TensorProduct.one_def]
    · have h1 : ((b, Sum.inr m) : Ln p q r s) ≠ (a, Sum.inr k) := by simpa using h
      have h2 : ((b, Sum.inr m) : Ln p q 0 s) ≠ (a, Sum.inr k) := by simpa using h
      simp [pderiv_X, Pi.single_apply, h1, h2]
section Form
variable (b : Pol p q r 0 →ₗ[ℂ] Pol p q 0 s →ₗ[ℂ] ℂ)
end Form
end Delta
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Delta
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.Delta
theorem _root_.solution (a : Ix p q) (k : Fin s) (f : Pol p q r s) :
    dl p q r s (pderiv (a, Sum.inr k) f) =
      (pderiv ((a, Sum.inr k) : Ln p q 0 s)).toLinearMap.lTensor _ (dl p q r s f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dl_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    have h1 : pderiv (a, Sum.inr k) (f * X i) =
        pderiv (a, Sum.inr k) f * X i + f * pderiv (a, Sum.inr k) (X i) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    simp only [h1, map_add, map_mul, hf, dl_pderiv_inr_X_eq_lTensor]
    obtain ⟨b, m | m⟩ := i
    · rw [dl_XL, derR, LinearMap.lTensor_tmul]
      rfl
    · rw [dl_XR, derR, LinearMap.lTensor_tmul]
      rfl
end PositivityTheory.KReal.Delta
