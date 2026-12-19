-- Prove2me | solution 1 for CVQKD.Discrete.polarShift_intertwines
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:41:45.683555+00:00
-- url     : https://prove2.me/submissions/fd18c44e-8cc4-4818-8a10-ebd47eb81052

import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_24.hex_5f.Def_CVQKD_Discrete_Radial_Polar

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable (A : H →L[ℂ] H)

private theorem columnRoot_dense (hi : Function.Injective A) : DenseRange (columnRoot A) := by
  have hk : LinearMap.ker (columnRoot A).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hi
    have hh := columnRoot_norm A x
    change columnRoot A x = 0 at hx
    rw [hx,norm_zero] at hh
    exact (norm_eq_zero.mp hh.symm).trans (map_zero A).symm
  change Dense (LinearMap.range (columnRoot A).toLinearMap : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_range, columnRoot_adj, hk]
  simp

private theorem polarShift_root (hi : Function.Injective A) (x : H) :
    polarShift A (columnRoot A x) = A x := by
  exact LinearMap.extendOfNorm_eq (f := A.toLinearMap) (columnRoot_dense A hi)
    ⟨1,fun v => by simpa using (columnRoot_norm A v).ge⟩ x
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (A : H →L[ℂ] H)

theorem solution (hi : Function.Injective A) (B C : H →L[ℂ] H)
    (he : A ∘L B = C ∘L A) (he' : A ∘L adjoint B = adjoint C ∘L A) :
    polarShift A ∘L B = C ∘L polarShift A := by
  have h := congrArg (adjoint : (H →L[ℂ] H) → _) he'
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint,adjoint_adjoint] at h
  have hg : Commute ((adjoint A) ∘L A) B := by
    change ((adjoint A) ∘L A) ∘L B = B ∘L (adjoint A) ∘L A
    rw [comp_assoc,he,← comp_assoc,← h,comp_assoc]
  have hr : CVQKD.Discrete.columnRoot A ∘L B = B ∘L CVQKD.Discrete.columnRoot A := by
    rw [CVQKD.Discrete.columnRoot,CFC.sqrt_eq_real_sqrt _ ((nonneg_iff_isPositive _).mpr (gram_positive A))]
    exact hg.cfcₙ_real Real.sqrt
  ext x : 1
  refine (columnRoot_dense A hi).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [comp_apply,← comp_apply B,← hr,comp_apply, polarShift_root A hi,comp_apply,
    polarShift_root A hi,← comp_apply,he,comp_apply]
