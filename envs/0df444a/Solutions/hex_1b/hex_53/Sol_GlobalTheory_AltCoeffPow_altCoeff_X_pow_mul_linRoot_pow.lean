-- Prove2me | solution 1 for GlobalTheory.AltCoeffPow.altCoeff_X_pow_mul_linRoot_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:03.189177+00:00
-- url     : https://prove2.me/submissions/6d6fd537-c1bc-47ed-8495-166983513147

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
import Theorems.hex_96.hex_9e.Thm_GlobalTheory_AltCoeffPow_coeff_X_pow_mul_lin_pow
import Theorems.hex_23.hex_fd.Thm_GlobalTheory_AltCoeffPow_eval_iterate_pderiv_detE
import Theorems.hex_a3.hex_28.Thm_GlobalTheory_AltCoeffPow_eval_detE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow
namespace GlobalTheory.AltCoeffPow
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ)
    (n : ι → Fin N → ℕ) (u : ι → Fin N → ℝ) (τ' : ι) (i : Fin N) (m M : ℕ)
    (h : M + m = ∑ τ, ∑ c, n τ c) :
    altCoeff n (X (τ', i) ^ m * linRoot u ^ M) = (-1) ^ (dimFl ι N + M) * (M.factorial : ℝ) *
      (eval (u τ') ((pderiv i)^[m] (detE (n τ'))) *
        ∏ τ ∈ univ.erase τ', eval (u τ) (detE (n τ))) := by
  have hl : (X (τ', i) ^ m * linRoot u ^ M : MvPolynomial (ι × Fin N) ℝ) =
      C ((-1) ^ M) * (X (τ', i) ^ m * (∑ x : ι × Fin N, u x.1 x.2 • X x) ^ M) := by
    simp only [linRoot, smul_eq_C_mul, map_pow, map_neg, map_one]
    rw [neg_pow]; ring
  set F : ι → Equiv.Perm (Fin N) → ℝ := fun τ σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ j, dv (Finsupp.single (τ', i) m (τ, j)) (n τ (σ j)) (u τ j) with hF
  have hc : ∀ σ : ι → Equiv.Perm (Fin N), (∏ τ, ((Equiv.Perm.sign (σ τ) : ℤ) : ℝ)) *
      coeff (Finsupp.equivFunOnFinite.symm (fun x : ι × Fin N => n x.1 (σ x.1 x.2)))
        (X (τ', i) ^ m * linRoot u ^ M : MvPolynomial (ι × Fin N) ℝ) =
      (-1) ^ M * (M.factorial : ℝ) * ∏ τ, F τ (σ τ) := by
    intro σ
    rw [hl, coeff_C_mul, coeff_X_pow_mul_lin_pow _ (fun x : ι × Fin N => u x.1 x.2)]
    · simp only [hF, Finset.prod_mul_distrib, Fintype.prod_prod_type,
        Finsupp.coe_equivFunOnFinite_symm]
      ring
    · rw [h, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      exact (Equiv.sum_comp (σ τ) (n τ)).symm
  have hp : ∑ σ : ι → Equiv.Perm (Fin N), ∏ τ, F τ (σ τ) = ∏ τ, ∑ σ, F τ σ := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h1 : ∑ σ, F τ' σ = eval (u τ') ((pderiv i)^[m] (detE (n τ'))) := by
    rw [eval_iterate_pderiv_detE]
    simp [hF, Finsupp.single_apply]
  have h2 : ∀ τ ∈ univ.erase τ', ∑ σ, F τ σ = eval (u τ) (detE (n τ)) := by
    intro τ hτ
    rw [eval_detE]
    have := (Finset.ne_of_mem_erase hτ).symm
    simp [hF, Finsupp.single_apply, this]
  unfold altCoeff
  rw [Finset.sum_congr rfl (fun σ _ => hc σ), ← Finset.mul_sum, hp,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ'), h1, Finset.prod_congr rfl h2, pow_add]
  ring
end GlobalTheory.AltCoeffPow
