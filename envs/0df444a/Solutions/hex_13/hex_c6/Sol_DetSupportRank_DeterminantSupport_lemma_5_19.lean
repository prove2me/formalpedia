-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.lemma_5_19
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T09:11:51.591573+00:00
-- url     : https://prove2.me/submissions/cf8c81ea-273d-4a5f-acf1-5522e5ebc87c

import Definitions.hex_e1.hex_f1.Def_DetSupportRank_DeterminantSupport_Cokernels

noncomputable section
open scoped BigOperators
namespace DetSupportRank.DeterminantSupport
open Classical

theorem l519_hom_iff {K V D : Type*} [Field K] (p : V → D → ℤ) (u : D → ℤ)
    (f : MvPolynomial V K) :
    MvPolynomial.IsWeightedHomogeneous p f u → ∀ e ∈ f.support, monomialDegree p e = u := by
  intro hf e he
  have := hf (MvPolynomial.mem_support_iff.1 he)
  rw [← this, Finsupp.weight_apply]
  unfold monomialDegree
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [natCast_zsmul]

theorem l519_detHom {K : Type*} [Field K] {n : ℕ} (c : Equiv.Perm (Fin n) → Kˣ)
    (p : Fin n × Fin n → Fin n → ℤ) (u : Fin n → ℤ)
    (hp : ∀ σ : Equiv.Perm (Fin n), ∑ i, p (i, σ i) = u) :
    MvPolynomial.IsWeightedHomogeneous p (determinantSupportPolynomial c) u := by
  unfold determinantSupportPolynomial
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro σ _
  have := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => MvPolynomial.X (i, σ i))
    (fun i => p (i, σ i)) (w := p) (R := K)
    (fun i _ => MvPolynomial.isWeightedHomogeneous_X K p (i, σ i))
  rw [hp σ] at this
  exact this.C_mul _

theorem l519_rowsum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ i, rowWeight (m := n) (i, σ i) = fun _ => 1 := by
  funext t; simp [rowWeight, Finset.sum_apply]

theorem l519_colsum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ i, columnWeight (d := n) (i, σ i) = fun _ => 1 := by
  funext t
  simp only [columnWeight, Finset.sum_apply]
  rw [Equiv.sum_comp σ (fun j => if j = t then (1 : ℤ) else 0)]
  simp

theorem l519_aux {K : Type*} [Field K] {V : Type*} {N : ℕ}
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

theorem l519_initial {K : Type*} [Field K] {n N : ℕ} (G : MvPolynomial (Fin n × Fin n) K)
    (w0 : Fin n → ℤ) (hG : ∀ e ∈ G.support, monomialDegree columnWeight e = w0) (i : Fin N) :
    initialForm columnWeight (fun _ _ => 0) (Pi.single i G : Fin N → MvPolynomial (Fin n × Fin n) K)
      = Pi.single i G := by
  have hS : ∀ w ∈ freeDegreeSupport columnWeight (fun _ _ => 0)
      (Pi.single i G : Fin N → MvPolynomial (Fin n × Fin n) K), w = w0 := by
    intro w hw
    unfold freeDegreeSupport at hw
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨j, e, he, rfl⟩ := hw
    by_cases hj : j = i
    · subst hj; simp only [Pi.single_eq_same] at he; simp [hG e he] <;> rfl
    · simp [Pi.single_eq_of_ne hj] at he
  unfold initialForm
  split_ifs with hx
  · have hw := hS _ (Classical.choose_spec hx).1
    funext j
    unfold freeComponent
    rw [hw]
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, add_zero]
      conv_rhs => rw [G.as_sum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun e he => ?_
      dsimp only
      rw [if_pos (by rw [hG e he]; exact add_zero w0)]
      rfl
    · simp [Pi.single_eq_of_ne hj]
  · push Not at hx
    by_contra hne
    have : G ≠ 0 := by
      intro h0; apply hne; simp [h0]
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.2 this
    have hmem : w0 ∈ freeDegreeSupport columnWeight (fun _ _ => 0)
        (Pi.single i G : Fin N → MvPolynomial (Fin n × Fin n) K) := by
      unfold freeDegreeSupport
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, e, by simpa using he, by simp [hG e he] <;> rfl⟩
    obtain ⟨v, hv, hlt⟩ := hx w0 hmem
    rw [hS v hv] at hlt
    obtain ⟨j, _, hj⟩ := hlt
    exact lt_irrefl _ hj

end DetSupportRank.DeterminantSupport

open DetSupportRank.DeterminantSupport in
theorem solution {K : Type*} [Field K] {n N : ℕ} (hn : 0 < n)
    (c : Equiv.Perm (Fin n) → Kˣ) (a b : Fin N → Fin n → ℕ)
    (A : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n × Fin n) K))
    (k : ℕ) (hA : IsRelationWitness (determinantSupportPolynomial c) a b A k) :
    Annihilates (determinantSupportPolynomial c ^ k) (bigradedCokernel b A) := by
  classical
  set D := determinantSupportPolynomial c with hDdef
  have hrow := (l519_detHom c rowWeight (fun _ => 1) l519_rowsum).pow k
  have hcol := (l519_detHom c columnWeight (fun _ => 1) l519_colsum).pow k
  have hrow' := l519_hom_iff _ _ _ hrow
  have hcol' := l519_hom_iff _ _ _ hcol
  -- each basis image lies in the initial module
  have hbasis : ∀ i : Fin N, (Pi.single i (D ^ k) : Fin N → MvPolynomial (Fin n × Fin n) K)
      ∈ rowColumnInitial b A := by
    intro i
    apply Submodule.subset_span
    refine ⟨Pi.single i (D ^ k), ?_, ⟨k • (fun _ => (1 : ℤ)) + integerShifts b i, ?_⟩, ?_⟩
    · have := l519_aux A (D ^ k) hA.2 (Pi.single i 1)
      have h2 : D ^ k • (Pi.single i 1 : Fin N → MvPolynomial (Fin n × Fin n) K) =
          Pi.single i (D ^ k) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      rwa [h2] at this
    · have heq : (Pi.single i (D ^ k) : Fin N → MvPolynomial (Fin n × Fin n) K) =
          ∑ e ∈ (D ^ k).support, (D ^ k).coeff e • Pi.single i (MvPolynomial.monomial e 1) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          exact (D ^ k).as_sum
        · simp [Finset.sum_apply, Pi.single_eq_of_ne hj]
      rw [heq]
      refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, e, by rw [hrow' e he], rfl⟩
    · exact (l519_initial (D ^ k) _ hcol' i).symm
  have hall : ∀ v : Fin N → MvPolynomial (Fin n × Fin n) K, D ^ k • v ∈ rowColumnInitial b A := by
    intro v
    have hv : D ^ k • v = ∑ i, v i • (Pi.single i (D ^ k) : Fin N → MvPolynomial (Fin n × Fin n) K) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)
  intro x
  change (D ^ k) • (x : (Fin N → MvPolynomial (Fin n × Fin n) K) ⧸ rowColumnInitial b A) = 0
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    have h : (Submodule.Quotient.mk ((D ^ k) • v) :
        (Fin N → MvPolynomial (Fin n × Fin n) K) ⧸ rowColumnInitial b A) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (hall v)
    rw [Submodule.Quotient.mk_smul] at h
    exact h
