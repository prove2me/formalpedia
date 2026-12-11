-- Prove2me | solution 1 for SingularityLab.MatrixODE.HasMDerivAt.det
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:21:32.335922+00:00
-- url     : https://prove2.me/submissions/8138982c-7e28-4e56-8ef3-312a5f5b3e37

import Mathlib
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus


section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]



namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}





















/-- Derivative of a single Leibniz term. -/
private theorem hasDerivAt_prod_perm (hA : HasMDerivAt A A' t) (σ : Equiv.Perm n) :
    HasDerivAt (fun s => ∏ i, A s (σ i) i)
      (∑ i, (∏ j ∈ univ.erase i, A t (σ j) j) * A' (σ i) i) t := by
  have h := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => A s (σ i) i)
    (f' := fun i => A' (σ i) i) (x := t) fun i _ => hA (σ i) i
  simpa [Finset.prod_apply, smul_eq_mul] using h

/-- Expansion of `det (updateCol A i c)` along the replaced column. -/
private theorem det_updateCol_eq (M : Matrix n n ℝ) (i : n) (c : n → ℝ) :
    (M.updateCol i c).det =
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (c (σ i) * ∏ j ∈ univ.erase i, M (σ j) j) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

/-- **Jacobi's formula** `(det A)' = tr (adj A · A')`. -/
private theorem __p2m_sourceProof_b92ffab9b755bc76 (hA : HasMDerivAt A A' t) :
    HasDerivAt (fun s => (A s).det) ((A t).adjugate * A').trace t := by
  have h : HasDerivAt (fun s => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, A s (σ i) i)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ univ.erase i, A t (σ j) j) * A' (σ i) i) t :=
    HasDerivAt.fun_sum fun σ _ => (hA.hasDerivAt_prod_perm σ).const_mul _
  have hfun : (fun s => (A s).det) = fun s => ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A s (σ i) i := by
    funext s; rw [Matrix.det_apply']
  rw [hfun]
  convert h using 1
  -- identify the derivative with `tr (adj A · A')`
  have htr : ((A t).adjugate * A').trace =
      ∑ i, ((A t).updateCol i (fun k => A' k i)).det := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [htr]
  simp only [det_updateCol_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  ring





end HasMDerivAt

end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.HasMDerivAt.__p2m_sourceProof_b92ffab9b755bc76) := @SingularityLab.MatrixODE.HasMDerivAt.__p2m_sourceProof_b92ffab9b755bc76
