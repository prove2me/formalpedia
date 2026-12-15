-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P64.pureStateEntropyBalance
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:12:45.4887+00:00
-- url     : https://prove2.me/submissions/44f62707-04d0-445b-a07e-5769dcacd3d9

import Definitions.hex_97.hex_86.Def_QAlgorithms_Papers_Independent_Intakethird100_P64

noncomputable section

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P20
  (Copies redistributionMarginal subsystemEntropy forwardApply)

open QAlgorithms.Papers.Independent.Dependency50.P48 (densityPower)

open QAlgorithms.Papers.Independent.Intakethird100.P64

open scoped Matrix ComplexConjugate

open Polynomial

attribute [local instance] Classical.propDecidable Classical.decEq

theorem vn_tr_eq {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
    (a : Matrix K K ℂ) (b : Matrix F F ℂ) (ha : a.IsHermitian) (hb : b.IsHermitian)
    (h : ∀ k : ℕ, 1 ≤ k → (a ^ k).trace = (b ^ k).trace) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (cfc f a).trace = (cfc f b).trace := by
  classical
  set s : Finset ℝ := (Matrix.finite_real_spectrum (A := a)).toFinset ∪
    (Matrix.finite_real_spectrum (A := b)).toFinset ∪ {0}
  set p : ℝ[X] := Lagrange.interpolate s id f
  have hp : ∀ x ∈ s, p.eval x = f x := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp 0 (by simp [s]), hf]
  have e1 : cfc f a = cfc (fun x => p.eval x) a := by
    apply cfc_congr
    intro x hx
    exact (hp x (by simp [s, hx])).symm
  have e2 : cfc f b = cfc (fun x => p.eval x) b := by
    apply cfc_congr
    intro x hx
    exact (hp x (by simp [s, hx])).symm
  rw [e1, e2, cfc_polynomial p a ha.isSelfAdjoint, cfc_polynomial p b hb.isSelfAdjoint,
    Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [Matrix.trace_sum, Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hp0]
  · rw [h i hi]
theorem p64_pow_mm {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
    (M : Matrix K F ℂ) (j : ℕ) : (M * Mᴴ) ^ (j + 1) = M * (Mᴴ * M) ^ j * Mᴴ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

theorem p64_tr_mm {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [DecidableEq F]
    (M : Matrix K F ℂ) (k : ℕ) (hk : 1 ≤ k) :
    ((M * Mᴴ) ^ k).trace = ((Mᵀ * Mᵀᴴ) ^ k).trace := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : Mᵀ * Mᵀᴴ = (Mᴴ * M)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [h1, ← Matrix.transpose_pow, Matrix.trace_transpose, p64_pow_mm, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← pow_succ']

theorem p64_marg {X K F : Type*} [Fintype X] [Fintype K] [Fintype F] (e : X ≃ K × F)
    (psi : EuclideanSpace ℂ X) :
    redistributionMarginal (pureDensity psi) (fun x => (e x).1) (fun x => (e x).2) =
      (Matrix.of fun k f => psi (e.symm (k, f))) * (Matrix.of fun k f => psi (e.symm (k, f)))ᴴ := by
  classical
  ext a b
  simp only [redistributionMarginal, pureDensity, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, RCLike.star_def]
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp (fun y => if _ then _ else _)]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a, Finset.sum_comm, Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hg; simp [Ne.symm hg]
    · simp
  · intro c _ hc; simp [hc]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem p64_ent_compl {X K F : Type*} [Fintype X] [Fintype K] [Fintype F] (e : X ≃ K × F)
    (psi : EuclideanSpace ℂ X) :
    subsystemEntropy (pureDensity psi) (fun x => (e x).1) (fun x => (e x).2) =
      subsystemEntropy (pureDensity psi) (fun x => (e x).2) (fun x => (e x).1) := by
  classical
  unfold subsystemEntropy vnEntropy
  have h1 := p64_marg e psi
  have h2 : redistributionMarginal (pureDensity psi) (fun x => (e x).2) (fun x => (e x).1) =
      (Matrix.of fun k f => psi (e.symm (k, f)))ᵀ * (Matrix.of fun k f => psi (e.symm (k, f)))ᵀᴴ :=
    p64_marg (e.trans (Equiv.prodComm K F)) psi
  rw [h1, h2]
  congr 3
  apply vn_tr_eq
  · exact Matrix.isHermitian_mul_conjTranspose_self _
  · exact Matrix.isHermitian_mul_conjTranspose_self _
  · intro k hk; exact p64_tr_mm _ k hk
  · simp

theorem solution {R A B : Type}
    [Fintype R] [Fintype A] [Fintype B] [Nonempty R] [Nonempty A] [Nonempty B]
    (psi : EuclideanSpace ℂ (R × (A × B))) (hpsi : IsState psi) :
    feedbackEntropyA psi = (1 / 2 : ℝ) * mutualRA psi + (1 / 2 : ℝ) * mutualAB psi := by
  have hR := p64_ent_compl (Equiv.refl (R × (A × B))) psi
  let e : R × (A × B) ≃ B × (R × A) :=
    ⟨fun p => (p.2.2, (p.1, p.2.1)), fun q => (q.2.1, (q.2.2, q.1)), fun _ => rfl, fun _ => rfl⟩
  have hB := p64_ent_compl e psi
  simp only [Equiv.refl_apply] at hR
  unfold mutualRA mutualAB
  have hB' : subsystemEntropy (pureDensity psi) (fun p : R × (A × B) => p.2.2) (fun p => (p.1, p.2.1)) =
      subsystemEntropy (pureDensity psi) (fun p : R × (A × B) => (p.1, p.2.1)) (fun p => p.2.2) := hB
  linarith
