-- Prove2me | solution 1 for GlobalTheory.QuasiPeriodicExp.fibre_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:04.876643+00:00
-- url     : https://prove2.me/submissions/ae9426a8-fcdd-48b9-bf32-733ebba0a406

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
import Theorems.hex_56.hex_d1.Thm_GlobalTheory_QuasiPeriodicExp_quot_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.QuasiPeriodicExp
namespace GlobalTheory.QuasiPeriodicExp
theorem _root_.solution {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : (A.map Complex.im).det ≠ 0)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0)
    (hper : ∀ l ∈ stdLat g, ∃ c : ℂ, ∀ z, f (z + per A l) = c * f z) (z : Fin g → ℂ) :
    f z = f 0 * Complex.exp ((fun k => (f 0)⁻¹ * fderiv ℂ f 0 (Pi.single k 1)) ⬝ᵥ z) := by
  set L := fderiv ℂ f 0
  set M : (Fin g → ℂ) →L[ℂ] ℂ := (f 0)⁻¹ • L with hM
  have hD : ∀ z, fderiv ℂ f z = (f z / f 0) • L := by
    intro z
    have e1 : HasFDerivAt (fun w => f (z + w)) (fderiv ℂ f z) 0 := by
      have h2 : HasFDerivAt (fun w : Fin g → ℂ => z + w) (ContinuousLinearMap.id ℂ _) 0 :=
        (hasFDerivAt_id (0 : Fin g → ℂ)).const_add z
      have h1 : HasFDerivAt f (fderiv ℂ f z) (z + 0) := by
        rw [add_zero]; exact (hf z).hasFDerivAt
      exact h1.comp (0 : Fin g → ℂ) h2
    have e2 : HasFDerivAt (fun w => (f z / f 0) * f w) ((f z / f 0) • L) 0 :=
      (hf 0).hasFDerivAt.const_mul _
    have heq : (fun w => f (z + w)) = fun w => (f z / f 0) * f w := by
      funext w
      have := quot_const hA hf hf0 hper w z
      rw [div_eq_div_iff (hf0 z) (hf0 0)] at this
      field_simp [hf0 0]
      linear_combination this
    rw [heq] at e1
    exact e1.unique e2
  set k : (Fin g → ℂ) → ℂ := fun z => f z * Complex.exp (-(M z)) with hk
  have hkd : ∀ z, HasFDerivAt k (0 : (Fin g → ℂ) →L[ℂ] ℂ) z := by
    intro z
    have h3 := (hf z).hasFDerivAt.mul (M.hasFDerivAt.neg.cexp)
    have hk' : k = (f * fun x => Complex.exp ((-⇑M) x)) := by
      funext x; simp [hk]
    rw [hk']
    refine h3.congr_fderiv ?_
    rw [hD z]
    ext v
    simp [hM, L]
    field_simp [hf0 0]
    ring
  have hkc : k z = k 0 := by
    have hdk : Differentiable ℂ k := fun z => (hkd z).differentiableAt
    exact is_const_of_fderiv_eq_zero hdk (fun z => (hkd z).fderiv) z 0
  have hMz : M z = (fun k => (f 0)⁻¹ * L (Pi.single k 1)) ⬝ᵥ z := by
    conv_lhs => rw [pi_eq_sum_univ z]
    simp [hM, dotProduct, map_sum, mul_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 3
    funext j
    simp [Pi.single_apply, eq_comm]
  simp only [hk, map_zero, neg_zero, Complex.exp_zero, mul_one] at hkc
  rw [← hMz, ← hkc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
end GlobalTheory.QuasiPeriodicExp
