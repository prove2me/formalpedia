-- Prove2me | solution 1 for MindUploadingTheory.MUT_record_decision_coarsening
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T06:10:02.933038+00:00
-- url     : https://prove2.me/submissions/97eac5d4-97ca-4c22-a828-708e84d62950

import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

open MindUploadingTheory
open scoped BigOperators Matrix ComplexOrder

theorem solution {I O R : Type}
    [Fintype I] [Fintype O] [Fintype R] [DecidableEq I] [DecidableEq R]
    [Nonempty I] [Nonempty R]
    (N : WildeQIT.QChannel I (O × I)) (decision : O → R) :
    ∃ C : WildeQIT.QChannel I (R × I), ∀ r X,
      MUT_recordBranch C r X =
        ∑ o, if decision o = r then MUT_recordBranch N o X else 0 := by
  let K (ko : N.ι × O) : Matrix (R × I) I ℂ :=
    fun ri j => if decision ko.2 = ri.1 then N.K ko.1 (ko.2, ri.2) j else 0
  have hprod (k : N.ι) (o : O) (i j : I) :
      ((K (k,o))ᴴ * K (k,o)) i j =
        ∑ a : I, star (N.K k (o,a) i) * N.K k (o,a) j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      _ = ∑ r : R, if decision o = r then
          ∑ a : I, star (N.K k (o,a) i) * N.K k (o,a) j else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [Matrix.conjTranspose_apply]
        by_cases h : decision o = r <;> simp [K, h]
      _ = _ := by simp
  have hc : (∑ v : N.ι × O, (K v)ᴴ * K v) = (1 : Matrix I I ℂ) := by
    ext i j
    simp only [Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [hprod]
    have h := congrArg (fun A : Matrix I I ℂ => A i j) N.complete
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type] using h
  let C : WildeQIT.QChannel I (R × I) :=
    { ι := N.ι × O
      K := K
      complete := hc }
  refine ⟨C, ?_⟩
  intro r X
  ext i j
  have ha (k : N.ι) (o : O) :
      (K (k,o) * X * (K (k,o))ᴴ) (r,i) (r,j) =
        if decision o = r then (N.K k * X * (N.K k)ᴴ) (o,i) (o,j) else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases h : decision o = r <;> simp [K, h]
  calc
    _ = ∑ ko : N.ι × O, (K ko * X * (K ko)ᴴ) (r,i) (r,j) := by
      change (∑ ko : N.ι × O, K ko * X * (K ko)ᴴ) (r,i) (r,j) = _
      rw [Matrix.sum_apply]
    _ = ∑ o : O, ∑ k : N.ι, if decision o = r then
        (N.K k * X * (N.K k)ᴴ) (o,i) (o,j) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [ha]
    _ = _ := by
      simp only [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro o _
      by_cases h : decision o = r <;>
        simp [h, MUT_recordBranch, WildeQIT.QChannel.apply, Matrix.sum_apply]
