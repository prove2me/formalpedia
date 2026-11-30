-- Prove2me | solution 2 for NullConeCut.finrank_le_of_cofinal_quarter_gap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:33:38.46862+00:00
-- url     : https://prove2.me/submissions/0a975272-bc0c-4c69-887c-21a9a425b293

import Mathlib
import Theorems.hex_9a.hex_85.Thm_NullConeLastCut_finite_dimensional_of_recovering_gram_comparison

open Filter Finset
open scoped Topology BigOperators Matrix MatrixOrder ComplexOrder

private theorem normSq_finset_sum {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : ι → H)
    (orthogonal : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) (P : Finset ι) :
    ‖∑ i ∈ P, v i‖ ^ 2 = ∑ i ∈ P, ‖v i‖ ^ 2 := by
  classical
  calc
    _ = (inner ℂ (∑ i ∈ P, v i) (∑ i ∈ P, v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i ∈ P, v i)
    _ = ∑ i ∈ P, ∑ j ∈ P, (inner ℂ (v i) (v j)).re := by
      simp only [sum_inner, inner_sum, Complex.re_sum]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [orthogonal i j hji.symm])
        (fun hn => (hn hi).elim)]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm

private theorem diagonal_psd {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (Matrix.diagonal (fun i => (w i : ℂ))).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hw i))

private theorem dim_of_bounded_diagonal_cuts {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : HilbertBasis ι ℂ H) (w : ι → ℝ) (c B : ℝ) (hc : 0 < c)
    (floor : ∀ i, c ≤ w i) (traceBound : ∀ P : Finset ι, ∑ i ∈ P, w i ≤ B) :
    FiniteDimensional ℂ H := by
  classical
  by_contra hx
  have : Infinite ι := not_finite_iff_infinite.mp (fun hf => by
    let : Finite ι := hf
    let _ := Fintype.ofFinite ι
    exact hx (Module.Finite.of_basis e.toOrthonormalBasis.toBasis))
  let j : ℕ ↪ ι := Infinite.natEmbedding ι
  let d := B + 1
  let γ := c / d
  let a (k : ℕ) := w (j k) / d
  have hB : 0 ≤ B := by simpa using traceBound ∅
  have hd : 0 < d := by dsimp [d]; positivity
  have hγ : 0 < γ := div_pos hc hd
  have ha (k : ℕ) : γ ≤ a k := div_le_div_of_nonneg_right (floor (j k)) hd.le
  have ha₀ (k : ℕ) : 0 ≤ a k := hγ.le.trans (ha k)
  have ha₁ (k : ℕ) : a k ≤ 1 := by
    apply (div_le_iff₀ hd).2
    have hk : w (j k) ≤ B := by simpa using traceBound {j k}
    simp only [one_mul, d]
    linarith
  have htrace (P : Finset ℕ) : ∑ k ∈ P, a k ≤ 1 := by
    have hsum : (∑ k ∈ P, w (j k)) ≤ B := by simpa only [Finset.sum_map] using traceBound (P.map j)
    simp only [a, ← Finset.sum_div]
    apply (div_le_iff₀ hd).2
    simp only [one_mul, d]
    linarith
  let v (k : ℕ) : H := ((Real.sqrt (a k) : ℝ) : ℂ) • e (j k)
  have hv (k : ℕ) : ‖v k‖ ^ 2 = a k := by
    simp [v, norm_smul, e.orthonormal.norm_eq_one,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ha₀ k)]
  have hort (k l : ℕ) (hkl : k ≠ l) : inner ℂ (v k) (v l) = 0 := by
    have hj : j k ≠ j l := fun h => hkl (j.injective h)
    simp [v, e.orthonormal.inner_eq_zero hj]
  let kept (n : ℕ) := range (n + 1)
  let A (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.diagonal (fun i => (a i : ℂ))
  have hA (n : ℕ) : (A n).trace.re = ∑ i ∈ kept n, a i := by
    simp [A, kept, Matrix.trace_diagonal, Complex.re_sum, Fin.sum_univ_eq_sum_range]
  have hA₂ (n : ℕ) : ((A n) ^ 2).trace.re = ∑ i ∈ kept n, a i ^ 2 := by
    simp only [A, kept, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum, Pi.pow_apply,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact Fin.sum_univ_eq_sum_range (fun i => a i ^ 2) (n + 1)
  have hpos (n : ℕ) : 0 ≤ A n := Matrix.nonneg_iff_posSemidef.2
    (diagonal_psd (fun i => a i) (fun i => ha₀ i))
  have hcont (n : ℕ) : A n ≤ 1 := by
    apply Matrix.le_iff.mpr
    have eq : 1 - A n = Matrix.diagonal (fun i : Fin (n + 1) => ((1 - a i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [A, hij, Complex.ofReal_sub]
    rw [eq]
    exact diagonal_psd (fun i => 1 - a i) (fun i => sub_nonneg.mpr (ha₁ i))
  have hrec (k : ℕ) : Tendsto (fun n => if k ∈ kept n then v k else 0) atTop (𝓝 (v k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have hm : k ∈ kept n := mem_range.mpr (by omega)
    simp [hm]
  have hnonzero (n : ℕ) : 0 < (A n).trace.re := by
    rw [hA]
    exact hγ.trans_le ((ha 0).trans (Finset.single_le_sum (fun i _ => ha₀ i)
      (show 0 ∈ kept n from mem_range.mpr (by omega))))
  have hregular (n : ℕ) : γ * (A n).trace.re ^ 2 ≤ ((A n) ^ 2).trace.re := by
    rw [hA, hA₂]
    have hlo : 0 ≤ ∑ i ∈ kept n, a i := Finset.sum_nonneg (fun i _ => ha₀ i)
    calc
      _ ≤ γ * (∑ i ∈ kept n, a i) :=
        mul_le_mul_of_nonneg_left (by nlinarith [htrace (kept n)]) hγ.le
      _ = ∑ i ∈ kept n, γ * a i := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (ha i) (ha₀ i)
  have hnegative (P : Finset ℕ) :
      (inner ℂ (∑ i ∈ P, v i) ((-ContinuousLinearMap.id ℂ H) (∑ i ∈ P, v i))).re
        ≤ -γ * (P.card : ℝ) := by
    have hsum := Finset.sum_le_sum (s := P) (fun i _ => ha i)
    simp only [neg_apply, ContinuousLinearMap.id_apply, inner_neg_right, Complex.neg_re]
    have hnorm : (inner ℂ (∑ i ∈ P, v i) (∑ i ∈ P, v i)).re = ‖∑ i ∈ P, v i‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i ∈ P, v i)).symm
    rw [hnorm, normSq_finset_sum v hort P]
    simp_rw [hv]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  exact hx (NullConeLastCut.finite_dimensional_of_recovering_gram_comparison
    kept (fun _ => v) v (-ContinuousLinearMap.id ℂ H) (fun n => n + 1) A A
    1 1 γ zero_lt_one zero_lt_one hγ (fun _ => hort) hrec
    (fun n => by simp only [hA, hv]) hpos hcont hnonzero hpos
    (fun _ => by rw [one_smul]) (fun _ => by rw [one_smul]) hregular hγ
    (fun _ => inferInstance) (fun _ P _ => hnegative P))

theorem solution {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ι → ℝ) (response Z : Finset ι → ℝ) {c δ B : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (floor : ∀ i, c ≤ w i)
    (cofinal : ∀ S : Finset ι, ∃ P : Finset ι, S ⊆ P ∧ |response P| ≤ δ / 4 ∧
      Z P = (∑ i ∈ P, w i) * (response P - δ / 2) ∧ |Z P| ≤ B) :
    FiniteDimensional ℂ H ∧ (Module.finrank ℂ H : ℝ) ≤ 4 * B / (c * δ) := by
  classical
  have hw (i : ι) : 0 ≤ w i := hc.le.trans (floor i)
  have traceBound (S : Finset ι) : ∑ i ∈ S, w i ≤ 4 * B / δ := by
    obtain ⟨P, inclusion, small, formula, bounded⟩ := cofinal S
    have nonnegative : 0 ≤ ∑ i ∈ P, w i := Finset.sum_nonneg (fun i _ => hw i)
    have upper := (le_abs_self _).trans small
    have weighted := mul_le_mul_of_nonneg_left upper nonnegative
    have negative := (abs_le.mp bounded).1
    rw [formula] at negative
    apply (Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun i _ _ => hw i)).trans
    rw [le_div_iff₀ hδ]
    nlinarith only [weighted, negative]
  have : FiniteDimensional ℂ H := dim_of_bounded_diagonal_cuts b w c (4 * B / δ) hc floor traceBound
  have : Finite ι := b.orthonormal.linearIndependent.finite
  let _ := Fintype.ofFinite ι
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis]
  have h := (Finset.sum_le_sum (s := (univ : Finset ι)) (fun i _ => floor i)).trans (traceBound univ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (le_div_iff₀ (mul_pos hc hδ)).2
  have scaled := mul_le_mul_of_nonneg_right h hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at scaled
  simpa only [mul_assoc] using scaled
