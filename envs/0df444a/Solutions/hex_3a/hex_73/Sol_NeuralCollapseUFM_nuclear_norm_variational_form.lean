-- Prove2me | solution 1 for NeuralCollapseUFM.nuclear_norm_variational_form
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:07:52.450612+00:00
-- url     : https://prove2.me/submissions/d52b1293-d879-41d9-a0b7-c83a40b51522

import Mathlib
import Definitions.hex_43.hex_76.Def_NeuralCollapseUFM_Basic

open Matrix Filter Topology

namespace NeuralCollapseUFM

theorem _root_.solution {K N d : ℕ} (Z : Matrix (Fin K) (Fin N) ℝ) (α : ℝ)
    (hα : 0 < α) (hd : Z.rank ≤ d) :
    (∀ (W : Matrix (Fin K) (Fin d) ℝ) (H : Matrix (Fin d) (Fin N) ℝ), W * H = Z →
      nuclearNorm Z ≤ 1 / (2 * Real.sqrt α) * (frobSq W + α * frobSq H)) ∧
    ∃ (W : Matrix (Fin K) (Fin d) ℝ) (H : Matrix (Fin d) (Fin N) ℝ), W * H = Z ∧
      nuclearNorm Z = 1 / (2 * Real.sqrt α) * (frobSq W + α * frobSq H) := by
  classical
  have hs : (Z * Zᵀ).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self Z
  have spectral : nuclearNorm Z = ∑ i, Real.sqrt (hs.eigenvalues i) := by
    unfold nuclearNorm
    rw [hs.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    rfl
  let U : Matrix (Fin K) (Fin K) ℝ := hs.eigenvectorUnitary
  let B := Uᵀ * Z
  let e := hs.eigenvalues
  let σ := fun i => Real.sqrt (e i)
  have hp : (Z * Zᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose Z
  have he (i) : 0 ≤ e i := hp.eigenvalues_nonneg i
  have gram : B * Bᵀ = Matrix.diagonal e := by
    have h := hs.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [B,U,e, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hu : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have hut : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hs.eigenvectorUnitary
  have hub : U * B = Z := by simp [B, ← Matrix.mul_assoc, hu]
  let I := {i : Fin K // e i ≠ 0}
  have hcard : Fintype.card I ≤ d := by
    calc
      _ = (Matrix.diagonal e).rank := (Matrix.rank_diagonal _).symm
      _ = (B * Bᵀ).rank := by rw [gram]
      _ ≤ B.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Z.rank := Matrix.rank_mul_le_right _ _
      _ ≤ d := hd
  let ι : I ↪ Fin d := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hcard)
  let P : Matrix (Fin K) (Fin d) ℝ := Matrix.of fun i j =>
    if hi : e i ≠ 0 then (if ι ⟨i,hi⟩ = j then 1 else 0) else 0
  let mask := fun i => if e i = 0 then (0:ℝ) else 1
  have pp : P * Pᵀ = Matrix.diagonal mask := by
    ext i k
    by_cases hi : e i = 0
    · by_cases hik : i = k <;> simp [P, mask, Matrix.mul_apply, hi, Matrix.diagonal_apply, hik]
    · by_cases hk : e k = 0
      · have hik : i ≠ k := by rintro rfl; contradiction
        simp [P, mask, Matrix.mul_apply, hi, hk, Matrix.diagonal_apply, hik]
      · simp [P, mask, Matrix.mul_apply, hi, hk, Matrix.diagonal_apply, Finset.sum_ite_eq,
          ite_mul, mul_ite, eq_comm] <;> grind
  have bz (i) (hi : e i = 0) (j) : B i j = 0 := by
    have h := congrArg (fun T : Matrix (Fin K) (Fin K) ℝ => T i i) gram
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, hi, ← sq] at h
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (B i k))).mp h j (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hj
  let t := fun i => Real.sqrt (Real.sqrt α * σ i)
  let q := fun i => (t i)⁻¹
  have ts (i) : (t i)^2 = Real.sqrt α * σ i := Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have tn (i) (hi : e i ≠ 0) : t i ≠ 0 := by
    have := (he i).lt_of_ne' hi
    dsimp [t,σ]
    positivity
  let W := U * Matrix.diagonal t * P
  let H := Pᵀ * Matrix.diagonal q * B
  constructor
  · intro W' H' hprod
    have weighted : Real.sqrt ((1 : ℝ) * α) * nuclearNorm (W' * H') ≤
        (1:ℝ) / 2 * frobSq W' + α / 2 * frobSq H' := by
      let W := W'
      let H := H'
      have hs : ((W * H) * (W * H)ᵀ).IsHermitian := by
        simpa using Matrix.isHermitian_mul_conjTranspose_self (W * H)
      unfold nuclearNorm
      rw [hs.roots_charpoly_eq_eigenvalues, Multiset.map_map]
      change Real.sqrt ((1 : ℝ) * α) * (∑ i, Real.sqrt (hs.eigenvalues i)) ≤ _
      let U : Matrix (Fin K) (Fin K) ℝ := hs.eigenvectorUnitary
      let A := Uᵀ * W
      let B := A * H
      let σ := fun i => Real.sqrt (hs.eigenvalues i)
      let D := Matrix.diagonal (fun i => (σ i)⁻¹)
      let V := D * B
      have uort : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hs.eigenvectorUnitary
      have ev (i) : σ i ^ 2 = hs.eigenvalues i := by
        apply Real.sq_sqrt
        have hp : ((W * H) * (W * H)ᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose (W * H)
        exact hp.eigenvalues_nonneg i
      have gram : B * Bᵀ = Matrix.diagonal hs.eigenvalues := by
        have h := hs.conjStarAlgAut_star_eigenvectorUnitary
        rw [Unitary.conjStarAlgAut_star_apply] at h
        simpa [B,A,U, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Function.comp_def] using h
      have bv : B * Vᵀ = Matrix.diagonal σ := by
        have vt : Vᵀ = Bᵀ * D := by rw [show V = D * B from rfl, Matrix.transpose_mul, show Dᵀ = D from Matrix.diagonal_transpose _]
        rw [vt, ← Matrix.mul_assoc, gram, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        change hs.eigenvalues i * (σ i)⁻¹ = σ i
        rw [← ev i]
        by_cases hz : σ i = 0 <;> simp [hz, pow_two, mul_assoc]
      have vv : V * Vᵀ = Matrix.diagonal (fun i => if σ i = 0 then 0 else 1) := by
        change (D * B) * Vᵀ = _
        rw [Matrix.mul_assoc, bv, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hz : σ i = 0 <;> simp [hz]
      let C := Aᵀ * V
      have trF {m p : Type} [Fintype m] [Fintype p] (T : Matrix m p ℝ) :
          (T * Tᵀ).trace = frobSq T := by simp [Matrix.trace, Matrix.mul_apply, frobSq, pow_two]
      have fa : frobSq A = frobSq W := by
        rw [← trF, ← trF]
        simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ W Wᵀ, Matrix.trace_mul_cycle, uort, Matrix.one_mul]
      have fc : frobSq C ≤ frobSq A := by
        rw [← trF]
        simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ V Vᵀ, vv]
        simp only [Matrix.trace, frobSq]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro i _
        rw [Matrix.diag_apply, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> nlinarith [sq_nonneg (A j i)]
      have pairing : (∑ i, ∑ j, C i j * H i j) = ∑ i, σ i := by
        calc
          _ = (H * Cᵀ).trace := by simp [Matrix.trace, Matrix.mul_apply, mul_comm]
          _ = (B * Vᵀ).trace := by
            simp only [C, B, Matrix.transpose_mul, Matrix.transpose_transpose]
            rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
          _ = _ := by simp [bv, Matrix.trace_diagonal]
      have young (i j) : Real.sqrt ((1 : ℝ) * α) * (C i j * H i j) ≤
          (1 : ℝ) / 2 * C i j ^ 2 + α / 2 * H i j ^ 2 := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1)]
        simp only [Real.sqrt_one, one_mul]
        nlinarith only [sq_nonneg (C i j - Real.sqrt α * H i j),
          congrArg (fun z : ℝ => z * H i j ^ 2) (Real.sq_sqrt hα.le)]
      change Real.sqrt ((1 : ℝ) * α) * (∑ i, σ i) ≤ _
      rw [← pairing]
      calc
        _ ≤ ∑ i, ∑ j, ((1 : ℝ) / 2 * C i j ^ 2 + α / 2 * H i j ^ 2) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => young i j
        _ = (1 : ℝ) / 2 * frobSq C + α / 2 * frobSq H := by
          simp only [frobSq, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := by rw [fa] at fc; gcongr
    rw [hprod, one_mul] at weighted
    have hpα := Real.sqrt_pos.2 hα
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  · refine ⟨W,H,?_,?_⟩
    · change U * Matrix.diagonal t * P * (Pᵀ * Matrix.diagonal q * B) = Z
      rw [← hub]
      simp only [Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc P Pᵀ, pp]
      ext i j
      simp only [Matrix.diagonal_mul]
      by_cases hi : e i = 0
      · simp [mask, hi, bz i hi]
      · simp [mask, hi, q, ← mul_assoc, tn i hi]
    · have trF {m p : Type} [Fintype m] [Fintype p] (T : Matrix m p ℝ) :
          (T * Tᵀ).trace = frobSq T := by simp [Matrix.trace, Matrix.mul_apply, frobSq, pow_two]
      have fw : frobSq W = ∑ i, (t i)^2 * mask i := by
        rw [← trF]
        simp only [W, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P Pᵀ, pp, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc, hut, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have fh : frobSq H = ∑ i, (q i)^2 * e i * mask i := by
        rw [← trF]
        simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B Bᵀ, gram, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc, pp, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [spectral, fw, fh]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change σ i = _
      by_cases hzero : e i = 0
      · simp [mask,σ,hzero]
      · simp only [mask,if_neg hzero,mul_one,q,inv_pow,ts]
        have hσ : σ i ^ 2 = e i := Real.sq_sqrt (he i)
        have hpos : 0 < σ i := Real.sqrt_pos.2 ((he i).lt_of_ne' hzero)
        have ha := Real.sqrt_pos.2 hα
        rw [← hσ]
        field_simp
        nlinarith only [Real.sq_sqrt hα.le]

end NeuralCollapseUFM
