-- Prove2me | solution 1 for P2M_GlobalTheory_T_aeval_sum_elim_eq_zero_of_mem_pts__fa980e0eb4b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:33.132949+00:00
-- url     : https://prove2.me/submissions/4969992c-d7f7-47ed-a3f2-a5d0d57fe14e

import Mathlib
import Definitions.hex_03.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPts
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPtsStatement
import Theorems.hex_13.hex_32.Thm_GlobalTheory_ClassFin_aeval_sum_elim_eq_zero_of_mem_pts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ F : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℚ, (∀ g ∈ Γ, ∀ h ∈ Γ, MvPolynomial.aeval (Sum.elim (fun ij : ι × ι => g ij.1 ij.2) (fun ij : ι × ι => h ij.1 ij.2)) F = (0 : ℂ)) → ∀ (R : Type) [CommRing R] [Algebra ℚ R], ∀ x ∈ pts Γ R, ∀ y ∈ pts Γ R, MvPolynomial.aeval (Sum.elim (fun ij : ι × ι => x ij.1 ij.2) (fun ij : ι × ι => y ij.1 ij.2)) F = (0 : R) := by
  first | exact @GlobalTheory.ClassFin.aeval_sum_elim_eq_zero_of_mem_pts | exact GlobalTheory.ClassFin.aeval_sum_elim_eq_zero_of_mem_pts | (intros; apply GlobalTheory.ClassFin.aeval_sum_elim_eq_zero_of_mem_pts <;> assumption)
end _root_.GlobalTheory.T
