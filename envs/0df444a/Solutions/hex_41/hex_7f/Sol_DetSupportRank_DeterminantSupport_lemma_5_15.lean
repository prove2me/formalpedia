-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.lemma_5_15
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T09:08:20.944768+00:00
-- url     : https://prove2.me/submissions/0af68a0e-4370-410b-945b-134a73d01f69

import Definitions.hex_e1.hex_f1.Def_DetSupportRank_DeterminantSupport_Cokernels

noncomputable section
open scoped BigOperators
namespace DetSupportRank.DeterminantSupport

theorem l515_aux {K : Type*} [Field K] {V : Type*} {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (MvPolynomial V K)) (F : MvPolynomial V K)
    (hF : A.det ∣ F) (v : Fin N → MvPolynomial V K) :
    F • v ∈ matrixImage A := by
  obtain ⟨g, rfl⟩ := hF
  have h1 : A.det • v ∈ matrixImage A := by
    refine ⟨A.adjugate.mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [mul_comm, mul_smul]
  exact (matrixImage A).smul_mem g h1

end DetSupportRank.DeterminantSupport

open DetSupportRank.DeterminantSupport in
theorem solution {K : Type*} [Field K] {n N : ℕ} (hn : 0 < n)
    (c : Equiv.Perm (Fin n) → Kˣ) (a b : Fin N → Fin n → ℕ)
    (A : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n × Fin n) K))
    (k : ℕ) (hA : IsRelationWitness (determinantSupportPolynomial c) a b A k) :
    Annihilates (determinantSupportPolynomial c ^ k) (rowCokernel b A) := by
  intro x
  change (determinantSupportPolynomial c ^ k) •
    (x : (Fin N → MvPolynomial (Fin n × Fin n) K) ⧸ matrixImage A) = 0
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    have h : (Submodule.Quotient.mk ((determinantSupportPolynomial c ^ k) • v) :
        (Fin N → MvPolynomial (Fin n × Fin n) K) ⧸ matrixImage A) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (l515_aux A _ hA.2 v)
    rw [Submodule.Quotient.mk_smul] at h
    exact h
