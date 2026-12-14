-- Prove2me | solution 1 for DetComplexityPowerSum.Quadratic.claim_3_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:20:32.064575+00:00
-- url     : https://prove2.me/submissions/47254c33-0b0e-4abc-adc9-eb1f3ae37576

import Mathlib
import Definitions.hex_9a.hex_1c.Def_PermanentCubic
import Definitions.hex_52.hex_fe.Def_DetComplexityPowerSum_Quadratic_KernelNormalizers
open Matrix MvPolynomial OAI.PermanentBorder

open DetComplexityPowerSum.Quadratic

namespace P2M_1707a385

/-- Leibniz rule for a finite product. -/
theorem derivation_prod {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [smul_eq_mul]
    rw [add_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- Jacobi's formula for a derivation: `D (det P) = tr (adj P · D P)`. -/
theorem derivation_det {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) {m : ℕ} (P : Matrix (Fin m) (Fin m) R) :
    D P.det = ∑ i, ∑ k, P.adjugate i k * D (P k i) := by
  have key : ∀ i, ∑ k, P.adjugate i k * D (P k i) =
      (P.updateCol i (fun k => D (P k i))).det := by
    intro i
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mulVec, dotProduct]
  simp_rw [key]
  rw [det_apply', map_sum]
  simp_rw [det_apply']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Derivation.leibniz, derivation_prod, Derivation.map_intCast, smul_zero, add_zero,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), updateCol_self,
    Finset.prod_congr rfl (fun j hj => updateCol_ne (Finset.ne_of_mem_erase hj))]
  ring

/-- The polynomial matrix `M₀ + ∑ Xᵥ Mᵥ`. -/
noncomputable def polyMat {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℂ) :=
  fun i j => C (M₀ i j) + ∑ v, C (M v i j) * X v

theorem affine_eq_det {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    affineMatrixPolynomial m M₀ M = (polyMat M₀ M).det := rfl

theorem mapMatrix_polyMat {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) :
    (eval a).mapMatrix (polyMat M₀ M) = pencil M₀ M a := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, polyMat, pencil, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, eval_add, eval_C, eval_sum, eval_mul, eval_X]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem eval_affine {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) :
    eval a (affineMatrixPolynomial m M₀ M) = (pencil M₀ M a).det := by
  rw [affine_eq_det, RingHom.map_det, mapMatrix_polyMat]

/-- Partial derivatives of `det (M₀ + ∑ xᵥ Mᵥ)` at `a`: `tr (adj M(a) · Mₗ)`. -/
theorem eval_pderiv_affine {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) (l : Fin n) :
    eval a (pderiv l (affineMatrixPolynomial m M₀ M)) =
      ∑ i, ∑ k, (pencil M₀ M a).adjugate i k * M l k i := by
  have hadj : ∀ i k, eval a ((polyMat M₀ M).adjugate i k) = (pencil M₀ M a).adjugate i k := by
    intro i k
    rw [← mapMatrix_polyMat M₀ M a, ← RingHom.map_adjugate]
    rfl
  have hder : ∀ k i, eval a (pderiv l (polyMat M₀ M k i)) = M l k i := by
    intro k i
    simp [polyMat, pderiv_X, Pi.single_apply]
  rw [affine_eq_det, derivation_det (pderiv l) (polyMat M₀ M), map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, hadj, hder]

/-- A singular `m × m` matrix has rank at most `m - 1`. -/
theorem rank_succ_le_of_det_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (h : A.det = 0) :
    A.rank + 1 ≤ m := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hr : Module.finrank ℂ (LinearMap.range A.mulVecLin) = A.rank := rfl
  rw [hr, Module.finrank_fin_fun] at h1
  have hvk : v ∈ LinearMap.ker A.mulVecLin := by simpa [LinearMap.mem_ker] using hAv
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨v, hvk⟩, by simpa using hv⟩
  omega

/-- If `rank A ≤ m - 2` then `adj A = 0`. -/
theorem adj_eq_zero_of_rank {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 2 ≤ m) :
    A.adjugate = 0 := by
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form A
  have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hA : A = V⁻¹ * (V * A * U) * U⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ hVd, one_mul, mul_assoc,
      mul_nonsing_inv _ hUd, mul_one]
  have hD : (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin m) - A.rank)) (Fin (Fintype.card (Fin m) - A.rank)) ℂ))
      = diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => 0)) := by
    rw [← fromBlocks_diagonal, diagonal_one, diagonal_zero]
  have hpos : 2 ≤ Fintype.card (Fin m) - A.rank := by simp; omega
  have h1 : (V * A * U).adjugate = 0 := by
    rw [hVU, adjugate_submatrix_equiv_self, hD, adjugate_diagonal]
    ext i j
    simp only [submatrix_apply, diagonal_apply, Matrix.zero_apply]
    split_ifs with h
    · apply Finset.prod_eq_zero_iff.mpr
      let k0 : Fin (Fintype.card (Fin m) - A.rank) := ⟨0, by omega⟩
      let k1 : Fin (Fintype.card (Fin m) - A.rank) := ⟨1, by omega⟩
      have hk01 : k0 ≠ k1 := by
        intro h'
        have := congrArg Fin.val h'
        simp [k0, k1] at this
      by_cases hk : e i = Sum.inr k0
      · refine ⟨Sum.inr k1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
        rw [hk]
        intro h'
        exact hk01 (Sum.inr_injective h').symm
      · exact ⟨Sum.inr k0, Finset.mem_erase.mpr ⟨fun h' => hk h'.symm, Finset.mem_univ _⟩,
          by simp⟩
    · rfl
  rw [hA, adjugate_mul_distrib, adjugate_mul_distrib, h1]
  simp

theorem part1 {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ)
    (h0 : eval a (affineMatrixPolynomial m M₀ M) = 0)
    (h1 : ∃ i : Fin n, eval a (pderiv i (affineMatrixPolynomial m M₀ M)) ≠ 0) :
    (pencil M₀ M a).rank + 1 = m := by
  have hdet : (pencil M₀ M a).det = 0 := by
    rw [← eval_affine]; exact h0
  have hle := rank_succ_le_of_det_eq_zero _ hdet
  by_contra hne
  have h2 : (pencil M₀ M a).rank + 2 ≤ m := by omega
  have hadj := adj_eq_zero_of_rank _ h2
  obtain ⟨l, hl⟩ := h1
  apply hl
  rw [eval_pderiv_affine, hadj]
  simp

end P2M_1707a385

theorem solution {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    (∀ a : Fin n → ℂ, eval a (affineMatrixPolynomial m M₀ M) = 0 →
      (∃ i : Fin n, eval a (pderiv i (affineMatrixPolynomial m M₀ M)) ≠ 0) →
      (pencil M₀ M a).rank + 1 = m) ∧
    (2 ≤ n → affineMatrixPolynomial m M₀ M = powerSum n →
      ∀ a ∈ polarSlice n, (pencil M₀ M a).rank + 1 = m) := by
  refine ⟨fun a h0 h1 => P2M_1707a385.part1 M₀ M a h0 h1, ?_⟩
  intro hn hF a ha
  obtain ⟨hz, hpen, _⟩ := ha
  apply P2M_1707a385.part1 M₀ M a
  · rw [hF]; exact hz
  · refine ⟨⟨n - 2, by omega⟩, ?_⟩
    have ha1 : a ⟨n - 2, by omega⟩ = 1 := hpen _ (by simp only [IsPenultimate]; omega)
    rw [hF]
    simp [powerSum, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, ha1]
    omega

