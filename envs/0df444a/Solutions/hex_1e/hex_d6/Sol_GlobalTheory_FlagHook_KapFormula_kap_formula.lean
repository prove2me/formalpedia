-- Prove2me | solution 1 for GlobalTheory.FlagHook.KapFormula.kap_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:58:27.470541+00:00
-- url     : https://prove2.me/submissions/cdaa62ae-9e53-4737-98d3-c9d4d8270796

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
import Theorems.hex_de.hex_00.Thm_GlobalTheory_FlagHook_KapFormula_sum_exp
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_FlagHook_KapFormula_iter_pderiv_hookR
import Theorems.hex_12.hex_d9.Thm_GlobalTheory_FlagHook_KapFormula_eval_detE_rho_ne_zero
import Theorems.hex_d2.hex_b1.Thm_GlobalTheory_FlagHook_KapFormula_degFl_eq_hookFl
import Theorems.hex_10.hex_ee.Thm_GlobalTheory_T_alternating_coefficient_formula
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_T_flag_degree_vandermonde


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
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula
namespace GlobalTheory.FlagHook.KapFormula
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (u : ι → Fin N → ℝ) (Q : ι → ℕ → MvPolynomial (ι × Fin N) ℝ), (∀ τ a b, a ≠ b → u τ a ≠ u τ b) → IsDecomp u Q → ∀ (τ τ' : ι) (i : Fin N) (k : ℕ), 1 ≤ k → k ≤ N → kap u k (X (τ', i) ^ (k - 1)) (Q τ k) = if τ' = τ then -(eval (u τ) ((pderiv i)^[k - 1] (hookR N k)) / eval (u τ) (detE (rho N))) else -(eval (u τ) (hookR N k) / eval (u τ) (detE (rho N)) * (eval (u τ') ((pderiv i)^[k - 1] (detE (rho N))) / eval (u τ') (detE (rho N)))) := by
  intro ι _ _ N u Q hu hQ τ τ' i k h1 hk
  have hE : ∀ t, eval (u t) (detE (rho N)) ≠ 0 := fun t => eval_detE_rho_ne_zero N _ (hu t)
  have hγ : (X (τ', i) ^ (k - 1) : MvPolynomial (ι × Fin N) ℝ).IsHomogeneous (k - 1) := by
    simpa using (isHomogeneous_X ℝ (τ', i)).pow (k - 1)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hD : ((dimFl ι N).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hD1 : ((dimFl ι N : ℝ) + 1) ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ (dimFl ι N + (dimFl ι N + 1)) = -1 := by
    rw [← add_assoc, pow_succ, ← two_mul, pow_mul]; simp
  have hfac : (((dimFl ι N + 1).factorial : ℕ) : ℝ)
      = ((dimFl ι N : ℝ) + 1) * (dimFl ι N).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hterm : ∀ r ∈ range k, (-1 : ℝ) ^ r *
      altCoeff (fun t => if t = τ then hookRho N k r else rho N)
        (X (τ', i) ^ (k - 1) * linRoot u ^ (dimFl ι N + 1))
      = -(((dimFl ι N : ℝ) + 1) * (dimFl ι N).factorial) * ((-1 : ℝ) ^ r *
        (eval (u τ') ((pderiv i)^[k - 1] (detE (if τ' = τ then hookRho N k r else rho N))) *
          ∏ t ∈ univ.erase τ', eval (u t) (detE (if t = τ then hookRho N k r else rho N)))) := by
    intro r hr
    rw [GlobalTheory.T.alternating_coefficient_formula ι N _ u τ' i (k - 1) (dimFl ι N + 1)
      (by rw [sum_exp N k r τ (Finset.mem_range.mp hr) hk]; omega), hsign, hfac]
    ring
  unfold kap
  rw [degFl_eq_hookFl u Q hQ τ k h1 hk _ hγ, GlobalTheory.T.flag_degree_vandermonde.1, hookFl, Finset.sum_congr rfl hterm,
    ← Finset.mul_sum, ← Finset.mul_prod_erase univ _ (Finset.mem_univ τ')]
  by_cases h : τ' = τ
  · subst h
    have hP : ∀ r, ∏ t ∈ univ.erase τ', eval (u t) (detE (if t = τ' then hookRho N k r else rho N))
        = ∏ t ∈ univ.erase τ', eval (u t) (detE (rho N)) := fun r =>
      Finset.prod_congr rfl fun t ht => by rw [if_neg (Finset.ne_of_mem_erase ht)]
    have hP0 : ∏ t ∈ univ.erase τ', eval (u t) (detE (rho N)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => hE t
    simp only [hP, if_true, ← mul_assoc, ← Finset.sum_mul, ← iter_pderiv_hookR]
    have := hE τ'
    field_simp
  · have hmem : τ ∈ univ.erase τ' := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
    have hP : ∀ r, ∏ t ∈ univ.erase τ', eval (u t) (detE (if t = τ then hookRho N k r else rho N))
        = eval (u τ) (detE (hookRho N k r)) *
          ∏ t ∈ (univ.erase τ').erase τ, eval (u t) (detE (rho N)) := fun r => by
      rw [← Finset.mul_prod_erase _ _ hmem, if_pos rfl]
      congr 1
      exact Finset.prod_congr rfl fun t ht => by rw [if_neg (Finset.ne_of_mem_erase ht)]
    have hP0 : ∏ t ∈ (univ.erase τ').erase τ, eval (u t) (detE (rho N)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => hE t
    have hR := iter_pderiv_hookR N k 0 i (u τ)
    simp only [Function.iterate_zero, id] at hR
    have hS : ∑ r ∈ range k, (-1 : ℝ) ^ r *
        (eval (u τ') ((pderiv i)^[k - 1] (detE (if τ' = τ then hookRho N k r else rho N))) *
          ∏ t ∈ univ.erase τ', eval (u t) (detE (if t = τ then hookRho N k r else rho N)))
        = eval (u τ) (hookR N k) * (eval (u τ') ((pderiv i)^[k - 1] (detE (rho N))) *
          ∏ t ∈ (univ.erase τ').erase τ, eval (u t) (detE (rho N))) := by
      rw [hR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hP, if_neg h]
      ring
    rw [hS, if_neg h, ← Finset.mul_prod_erase _ (fun t => eval (u t) (detE (rho N))) hmem]
    have := hE τ'
    have := hE τ
    field_simp
end GlobalTheory.FlagHook.KapFormula
