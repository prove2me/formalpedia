-- Prove2me | solution 1 for CliffordCert.Optimal.Tools.hermitian_norm_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:15.812203+00:00
-- url     : https://prove2.me/submissions/0432b21c-5337-4ce3-aa71-0da287a4f703

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open CliffordCert.Optimal
namespace T1Aux
variable {I : Type} [Fintype I] [DecidableEq I]
lemma spec (X : Mat I) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Mat I) * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Mat I) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl
lemma UstarU (X : Mat I) (hX : X.IsHermitian) :
    star (hX.eigenvectorUnitary : Mat I) * (hX.eigenvectorUnitary : Mat I) = 1 :=
  Unitary.coe_star_mul_self _
lemma conj_mul (U : Mat I) (hU : star U * U = 1) (d e : I → ℂ) :
    (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
  have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
lemma trace_conj (U : Mat I) (hU : star U * U = 1) (d : I → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
lemma traceNorm_eq (X : Mat I) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  set U : Mat I := (hX.eigenvectorUnitary : Mat I)
  have hU := UstarU X hX
  set B : Mat I := U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * star U
  have hB : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := (Matrix.PosSemidef.diagonal (R := ℂ) (n := I)
      (d := fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) (fun i => by
        simp only [Pi.zero_apply]; exact_mod_cast abs_nonneg _)).mul_mul_conjTranspose_same U
    simpa [B, Matrix.star_eq_conjTranspose] using this
  have hBB : B * B = Xᴴ * X := by
    have e1 : Xᴴ * X = (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) := by
      rw [hX.eq, ← spec X hX]
    rw [e1, conj_mul U hU, conj_mul U hU]
    have : (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ) * ((|hX.eigenvalues i| : ℝ) : ℂ)) =
        fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ) := by
      funext i; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
    rw [this]
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_unique hBB hB, trace_conj U hU]
  simp [Complex.ofReal_re]
lemma hsSq_eq (X : Mat I) (hX : X.IsHermitian) :
    hsSq X = ∑ i, (hX.eigenvalues i) ^ 2 := by
  set U : Mat I := (hX.eigenvectorUnitary : Mat I)
  have hU := UstarU X hX
  unfold hsSq
  have e1 : Xᴴ * X = (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) *
      (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) := by
    rw [hX.eq, ← spec X hX]
  rw [e1, conj_mul U hU, trace_conj U hU]
  simp [pow_two, ← Complex.ofReal_mul]
lemma eig_quad (X : Mat I) (hX : X.IsHermitian) (i : I) :
    (star ⇑(hX.eigenvectorBasis i) ⬝ᵥ (X *ᵥ ⇑(hX.eigenvectorBasis i))).re = hX.eigenvalues i ∧
    (star ⇑(hX.eigenvectorBasis i) ⬝ᵥ ⇑(hX.eigenvectorBasis i)).re = 1 := by
  refine ⟨(hX.eigenvalues_eq i).symm, ?_⟩
  have h1 := hX.eigenvectorBasis.orthonormal.1 i
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h1]
  simp
end T1Aux
open T1Aux in
theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (X : Mat I) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| ∧
    hsSq X = ∑ i, (hX.eigenvalues i) ^ 2 ∧
    WildeQIT.traceNorm X ≤ Real.sqrt (Fintype.card I) * hsNorm X ∧
    ∀ t : ℝ, (∀ v : I → ℂ, |(star v ⬝ᵥ (X *ᵥ v)).re| ≤ t * (star v ⬝ᵥ v).re) →
      (∀ i, |hX.eigenvalues i| ≤ t) ∧ hsSq X ≤ t * WildeQIT.traceNorm X ∧
      ((t : ℂ) • (1 : Mat I) + X).PosSemidef := by
  have hT := traceNorm_eq X hX
  have hH := hsSq_eq X hX
  refine ⟨hT, hH, ?_, ?_⟩
  · rw [hT, hsNorm, hH, ← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |hX.eigenvalues i|)
    simpa [sq_abs] using this
  · intro t ht
    have heig : ∀ i, |hX.eigenvalues i| ≤ t := by
      intro i
      obtain ⟨h1, h2⟩ := eig_quad X hX i
      have := ht (hX.eigenvectorBasis i)
      rwa [h1, h2, mul_one] at this
    refine ⟨heig, ?_, ?_⟩
    · rw [hH, hT, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (heig i) (abs_nonneg _)
    · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · refine Matrix.IsHermitian.add ?_ hX
        simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
      · intro v
        have hv := ht v
        have hXr : (star v ⬝ᵥ (X *ᵥ v)).im = 0 := by
          simpa using hX.im_star_dotProduct_mulVec_self v
        have hvv : (star v ⬝ᵥ v).im = 0 := by
          have := (Matrix.PosSemidef.one (n := I) (R := ℂ)).dotProduct_mulVec_nonneg v
          rw [Matrix.one_mulVec] at this
          exact (Complex.nonneg_iff.mp this).2.symm
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul]
        rw [Complex.nonneg_iff]
        constructor
        · simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, hvv]
          have := neg_abs_le (star v ⬝ᵥ (X *ᵥ v)).re
          nlinarith
        · simp only [Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, hvv, hXr]; ring
