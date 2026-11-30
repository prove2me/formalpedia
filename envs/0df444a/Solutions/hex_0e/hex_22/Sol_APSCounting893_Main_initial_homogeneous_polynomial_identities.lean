-- Prove2me | solution 1 for APSCounting893.Main.initial_homogeneous_polynomial_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:26:03.846651+00:00
-- url     : https://prove2.me/submissions/c8cfc3e7-e87a-4399-8ead-86fe53bffb33

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def initialHomogeneousPolynomial (n : ℕ) (A : Finset ℚ) :
    MvPolynomial (Fin (n+1)) ℚ :=
  ∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j

lemma initialHomogeneousPolynomial_homogeneous (n : ℕ) (A : Finset ℚ) :
    (initialHomogeneousPolynomial n A).IsHomogeneous A.card := by
  classical
  change (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j).IsHomogeneous _
  have h:=MvPolynomial.IsHomogeneous.prod A
    (fun k=>∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)
    (fun _=>1) (fun k hk=>MvPolynomial.IsHomogeneous.sum Finset.univ _ _
      (fun j hj=>(MvPolynomial.isHomogeneous_X ℚ j).C_mul (k^j.val)))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using h

lemma initialHomogeneousPolynomial_affine (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>MvPolynomial.X j))
      (initialHomogeneousPolynomial n A)=initialAffineSystemEquation A := by
  classical
  simp only [initialHomogeneousPolynomial,initialAffineSystemEquation,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    Algebra.algebraMap_self,MvPolynomial.algebraMap_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last,mul_one]
  exact add_comm _ _

lemma initialHomogeneousPolynomial_restrict (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (initialHomogeneousPolynomial (n+1) A)=initialHomogeneousPolynomial n A := by
  classical
  simp only [initialHomogeneousPolynomial,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.killCompl_C]
  rw [Fin.sum_univ_castSucc]
  have hLast : MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (MvPolynomial.X (Fin.last (n+1)) : MvPolynomial (Fin (n+1+1)) ℚ)=0 := by
    have hn : Fin.last (n+1)∉Set.range (Fin.castSucc : Fin (n+1) → Fin (n+1+1)) := by
      rintro ⟨j,hj⟩
      exact Fin.castSucc_ne_last j hj
    simp only [MvPolynomial.killCompl,MvPolynomial.aeval_X,dif_neg hn]
  rw [hLast,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hh:=MvPolynomial.killCompl_rename_app (Fin.castSucc_injective (n+1))
    (MvPolynomial.X j : MvPolynomial (Fin (n+1)) ℚ)
  rw [MvPolynomial.rename_X] at hh
  rw [hh]
  rfl
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_homogeneous_polynomial_identities_proof (n : ℕ) (A : Finset ℚ) :
    (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j :
      MvPolynomial (Fin (n+1)) ℚ).IsHomogeneous A.card ∧
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>MvPolynomial.X j))
      (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)=
        initialAffineSystemEquation A ∧
    MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (∏ k∈A,∑ j : Fin (n+1+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)=
        (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j) := by
  exact ⟨initialHomogeneousPolynomial_homogeneous n A,
    initialHomogeneousPolynomial_affine n A,initialHomogeneousPolynomial_restrict n A⟩
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution (n : ℕ) (A : Finset ℚ) :
    (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j :
      MvPolynomial (Fin (n+1)) ℚ).IsHomogeneous A.card ∧
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>MvPolynomial.X j))
      (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)=
        initialAffineSystemEquation A ∧
    MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (∏ k∈A,∑ j : Fin (n+1+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)=
        (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j) := by
  exact initial_homogeneous_polynomial_identities_proof n A
