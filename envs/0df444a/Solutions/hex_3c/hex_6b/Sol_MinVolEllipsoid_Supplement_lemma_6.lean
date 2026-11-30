-- Prove2me | solution 1 for MinVolEllipsoid.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:04:51.928592+00:00
-- url     : https://prove2.me/submissions/74504040-bf1c-4df4-8d91-22646888e5f4

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open Matrix
namespace MinVolEllipsoid.Supplement

/-- **Lemma 6** (Mittal & Hanasusanto, arXiv:1807.07507v4, Lemma 6, p.11, citing Horn–Johnson,
*Matrix Analysis*, Theorem 7.8.7).

If `M ∈ ℝ^{K×K}` is a square matrix with real entries such that `M + M⊤ ≻ 0`, then

`det(½(M + M⊤)) ≤ det(M)`.

**Formalization Note** The dimension is `n` (the paper's `K`). `M + M⊤ ≻ 0` is
`(M + Mᵀ).PosDef`. The conclusion is about `det M` itself, without absolute value. -/
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : (M + Mᵀ).PosDef) :
    ((1 / 2 : ℝ) • (M + Mᵀ)).det ≤ M.det  := by
  classical
  have pos1 : ∀ B : Matrix (Fin n) (Fin n) ℝ, B.PosSemidef → 1 ≤ (1 + B).det := by
    intro B hB
    have hH := hB.1
    have spec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
    have Uu : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have e : 1 + B = U * Matrix.diagonal (fun i => 1 + hH.eigenvalues i) * star U := by
      have d : Matrix.diagonal (fun i => 1 + hH.eigenvalues i)
          = 1 + Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℝ) := by
        rw [← Matrix.diagonal_one, Matrix.diagonal_add]
        rfl
      rw [d, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Uu, ← spec]
    rw [e, Matrix.det_mul_right_comm, Uu, Matrix.one_mul, Matrix.det_diagonal]
    have : ∀ i ∈ (Finset.univ : Finset (Fin n)), (1:ℝ) ≤ 1 + hH.eigenvalues i := fun i _ => by
      have := hB.eigenvalues_nonneg i
      linarith
    calc (1:ℝ) = ∏ i : Fin n, (1:ℝ) := by simp
      _ ≤ ∏ i, (1 + hH.eigenvalues i) := Finset.prod_le_prod (fun _ _ => zero_le_one) this
  have skew : ∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = -A → 1 ≤ (1 + A).det := by
    intro A hA
    have ne : ∀ t : ℝ, (1 + t • A).det ≠ 0 := by
      intro t h0
      obtain ⟨x, hx, hxe⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have q : x ⬝ᵥ (A *ᵥ x) = 0 := by
        have h1 : x ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (A *ᵥ x)] at h1
        linarith
      have h2 := congrArg (fun v => x ⬝ᵥ v) hxe
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, q,
        smul_zero, add_zero, dotProduct_zero] at h2
      exact hx (dotProduct_self_eq_zero.1 h2)
    have cont : Continuous fun t : ℝ => (1 + t • A).det :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    have pos : 0 < (1 + A).det := by
      rcases lt_trichotomy (1 + A).det 0 with h | h | h
      · exfalso
        have h0 : (1 + (0:ℝ) • A).det = 1 := by simp
        have h1 : (1 + (1:ℝ) • A).det = (1 + A).det := by rw [one_smul]
        have : (0:ℝ) ∈ Set.Icc ((fun t : ℝ => (1 + t • A).det) 1) ((fun t : ℝ => (1 + t • A).det) 0) := by
          constructor
          · show (1 + (1:ℝ) • A).det ≤ 0
            rw [h1]; exact h.le
          · show (0:ℝ) ≤ (1 + (0:ℝ) • A).det
            rw [h0]; exact zero_le_one
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn this
        exact ne t ht
      · exact absurd h (by have := ne 1; rwa [one_smul] at this)
      · exact h
    have sq : (1 + A).det * (1 + A).det = (1 + A * Aᵀ).det := by
      have e1 : (1 + A).det = (1 - A).det := by
        rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_one, hA, ← sub_eq_add_neg]
      conv_lhs => arg 2; rw [e1]
      rw [← Matrix.det_mul, hA]
      congr 1
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_neg]
      abel
    have ps : (A * Aᵀ).PosSemidef := by
      have h := Matrix.posSemidef_self_mul_conjTranspose A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have h2 := pos1 _ ps
    rw [← sq] at h2
    nlinarith
  set H : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (M + Mᵀ) with hHd
  have Hpd : H.PosDef := hM.smul (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, H = star B * B := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 Hpd.posSemidef)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  have Bd : IsUnit B.det := by
    refine isUnit_iff_ne_zero.2 (fun h => ?_)
    have := Hpd.det_pos
    rw [hB, Matrix.det_mul, Matrix.det_transpose, h, mul_zero] at this
    exact lt_irrefl _ this
  set C := B⁻¹ with hC
  have BC : B * C = 1 := Matrix.mul_nonsing_inv _ Bd
  have CB : C * B = 1 := Matrix.nonsing_inv_mul _ Bd
  have tCB : Bᵀ * Cᵀ = 1 := by rw [← Matrix.transpose_mul, CB, Matrix.transpose_one]
  set K : Matrix (Fin n) (Fin n) ℝ := M - H with hK
  have Ks : Kᵀ = -K := by
    rw [hK, hHd]
    ext i j
    simp [Matrix.transpose_apply]
    ring
  set A := Cᵀ * K * C with hAd
  have As : Aᵀ = -A := by
    rw [hAd, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Ks, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have fac : M = Bᵀ * (1 + A) * B := by
    have e1 : Bᵀ * A * B = K := by
      rw [hAd]
      calc Bᵀ * (Cᵀ * K * C) * B = (Bᵀ * Cᵀ) * K * (C * B) := by simp only [Matrix.mul_assoc]
        _ = K := by rw [tCB, CB, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, e1, ← hB, hK]
    abel
  have dH : H.det = B.det * B.det := by rw [hB, Matrix.det_mul, Matrix.det_transpose]
  have dM : M.det = H.det * (1 + A).det := by
    conv_lhs => rw [fac]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, dH]; ring
  rw [dM]
  exact le_mul_of_one_le_right Hpd.det_pos.le (skew A As)


end MinVolEllipsoid.Supplement

