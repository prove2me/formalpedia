-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.entropyTriangle
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:38:37.924063+00:00
-- url     : https://prove2.me/submissions/c3850c14-1e9f-429a-8ab5-d6fba6c953eb

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_66.hex_3b.Thm_QEntropyRemainder_ineq_2_7

noncomputable section

open scoped Matrix ComplexOrder ComplexConjugate MatrixOrder
open Matrix
open QAlgorithms (IsDensityMatrix traceLeft traceRight)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)

namespace EntropyTriangleProof

universe u v
variable {I : Type u} {J : Type v}
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def rootEntropy (z : ℂ) : ℝ := -(z.re * Real.log z.re)

private theorem entropy_roots (M : Matrix I I ℂ) (hM : M.IsHermitian) :
    entropy M = (M.charpoly.roots.map rootEntropy).sum := by
  unfold entropy
  rw [hM.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal,
    hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp [rootEntropy, Complex.re_sum, Finset.sum_neg_distrib, Function.comp_def]

private theorem padded_root_entropy (k : ℕ) (M : Matrix I I ℂ) :
    (((Polynomial.X ^ k * M.charpoly).roots).map rootEntropy).sum =
      (M.charpoly.roots.map rootEntropy).sum := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) M.charpoly_monic.ne_zero),
    Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add]
  simp [Multiset.nsmul_singleton, Multiset.sum_replicate, rootEntropy]

/-- The two marginals formed by flattening the coefficients of a pure state
have the same nonzero spectrum, with multiplicity. -/
private theorem entropy_gram_transpose (W : Matrix I J ℂ) :
    entropy (W * Wᴴ) = entropy (Wᵀ * Wᵀᴴ) := by
  have htranspose : Wᵀ * Wᵀᴴ = (Wᴴ * W)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [entropy_roots _ (Matrix.posSemidef_self_mul_conjTranspose _).1,
    entropy_roots _ (Matrix.posSemidef_self_mul_conjTranspose _).1,
    htranspose, Matrix.charpoly_transpose,
    ← padded_root_entropy (Fintype.card J) (W * Wᴴ),
    ← padded_root_entropy (Fintype.card I) (Wᴴ * W),
    Matrix.charpoly_mul_comm']

omit [DecidableEq I] [DecidableEq J] in
private theorem trace_right (M : Matrix (I × J) (I × J) ℂ) :
    (traceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceRight, Matrix.of_apply, Fintype.sum_prod_type]

omit [DecidableEq I] [DecidableEq J] in
private theorem trace_left (M : Matrix (I × J) (I × J) ℂ) :
    (traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem psd_right {M : Matrix (I × J) (I × J) ℂ} (h : M.PosSemidef) :
    (traceRight M).PosSemidef := by
  have heq : traceRight M = ∑ j : J, M.submatrix (fun i : I => (i, j)) (fun i : I => (i, j)) := by
    ext i i'
    simp only [traceRight, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun j _ => h.submatrix (fun i : I => (i, j))

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem psd_left {M : Matrix (I × J) (I × J) ℂ} (h : M.PosSemidef) :
    (traceLeft M).PosSemidef := by
  have heq : traceLeft M = ∑ i : I, M.submatrix (fun j : J => (i, j)) (fun j : J => (i, j)) := by
    ext j j'
    simp only [traceLeft, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun i _ => h.submatrix (fun j : J => (i, j))

private theorem entropy_eq_remainder_entropy (M : Matrix I I ℂ) (h : M.IsHermitian) :
    entropy M = QEntropyRemainder.vnEntropy M := by
  unfold entropy QEntropyRemainder.vnEntropy QEntropyRemainder.mlog
  have hfin := h.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range h.eigenvalues
  rw [cfc_mul (fun x : ℝ => x) Real.log M (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_id' ℝ M]

private theorem subadditivity (M : Matrix (I × J) (I × J) ℂ) (h : IsDensityMatrix M) :
    entropy M ≤ entropy (traceRight M) + entropy (traceLeft M) := by
  let d := QEntropyRemainder.traceNorm (M - Matrix.kronecker (traceRight M) (traceLeft M))
  have hh : (1 / 2 : ℝ) * d ^ 2 ≤
      QEntropyRemainder.vnEntropy (traceRight M) + QEntropyRemainder.vnEntropy (traceLeft M) -
        QEntropyRemainder.vnEntropy M := (QEntropyRemainder.ineq_2_7 M h).1
  rw [entropy_eq_remainder_entropy M h.1.1, entropy_eq_remainder_entropy _ (psd_right h.1).1, entropy_eq_remainder_entropy _ (psd_left h.1).1]
  exact sub_nonneg.mp ((by positivity : 0 ≤ (1 / 2 : ℝ) * d ^ 2).trans hh)

/-- Purify the state using the coefficients of its positive square root.
The complementary system to the first factor is the second factor together with the purifying register. -/
private theorem left_entropy_le_joint_add_right (M : Matrix (I × J) (I × J) ℂ) (h : IsDensityMatrix M) :
    entropy (traceRight M) ≤ entropy M + entropy (traceLeft M) := by
  let R := CFC.sqrt M
  have hR : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).1
  have hsq : R * Rᴴ = M := by
    rw [hR]
    exact CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr h.1)
  let W : Matrix (J × (I × J)) I ℂ := fun jc i => R (i, jc.1) jc.2
  let N := W * Wᴴ
  have hcompl : Wᵀ * Wᵀᴴ = traceRight M := by
    rw [← hsq]
    ext i i'
    change (∑ p : J × (I × J), R (i, p.1) p.2 * star (R (i', p.1) p.2)) =
      ∑ j : J, ∑ c : I × J, R (i, j) c * star (R (i', j) c)
    exact Fintype.sum_prod_type _
  have hright : traceRight N = traceLeft M := by
    rw [← hsq]
    ext j j'
    simp only [N, W, traceLeft, traceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    exact Finset.sum_comm
  have hleft : traceLeft N = Rᵀ * Rᵀᴴ := by
    ext c c'
    simp only [N, W, traceLeft, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hN : IsDensityMatrix N := by
    refine ⟨Matrix.posSemidef_self_mul_conjTranspose W, ?_⟩
    rw [← trace_right N, hright, trace_left M, h.2]
  have eN : entropy N = entropy (traceRight M) :=
    (entropy_gram_transpose W).trans (congrArg entropy hcompl)
  have eC : entropy (traceLeft N) = entropy M := by
    rw [hleft, ← entropy_gram_transpose R, hsq]
  simpa only [eN, hright, eC, add_comm] using subadditivity N hN

private theorem abs_entropy_sub_le (M : Matrix (I × J) (I × J) ℂ) (h : IsDensityMatrix M) :
    |entropy (traceRight M) - entropy (traceLeft M)| ≤ entropy M := by
  let e : I × J ≃ J × I := Equiv.prodComm I J
  let T := Matrix.reindex e e M
  have hright : traceRight T = traceLeft M := rfl
  have hleft : traceLeft T = traceRight M := rfl
  have hT : IsDensityMatrix T := by
    refine ⟨h.1.submatrix e.symm, ?_⟩
    rw [← trace_right T, hright, trace_left M, h.2]
  have hentropy : entropy T = entropy M := by
    rw [entropy_roots T hT.1.1, entropy_roots M h.1.1, Matrix.charpoly_reindex e]
  have h1 := left_entropy_le_joint_add_right M h
  have h2 := left_entropy_le_joint_add_right T hT
  rw [hright, hleft, hentropy] at h2
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

end EntropyTriangleProof

theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (rho : Mat (A × B)) (h : IsDensityMatrix rho) :
    |entropy (traceRight rho) - entropy (traceLeft rho)| ≤ entropy rho ∧
      entropy rho ≤ entropy (traceRight rho) + entropy (traceLeft rho) :=
  ⟨EntropyTriangleProof.abs_entropy_sub_le rho h, EntropyTriangleProof.subadditivity rho h⟩
