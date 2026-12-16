-- Prove2me | solution 1 for Werner2Copy.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:52:23.2357+00:00
-- url     : https://prove2.me/submissions/3130e478-7dc8-4c7c-b73d-f279339ef491

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor
import Definitions.hex_58.hex_48.Def_Werner2Copy_QV

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

namespace WTakagi

/-- A phase that makes the mixed term real after division by the off-diagonal entry. -/
private lemma phase (B C : ℂ) : ∃ y : ℂ, y ≠ 0 ∧ ∃ t : ℝ, B*y + C*conj y = t := by
  have aux (y : ℂ) (h : (B-conj C)*y = conj ((B-conj C)*y)) :
      ∃ t : ℝ, B*y + C*conj y = t := by
    simp only [map_mul, map_sub, Complex.conj_conj] at h
    have he : conj (B*y+C*conj y) = B*y+C*conj y := by
      simp only [map_add, map_mul, Complex.conj_conj]
      linear_combination -h
    exact Complex.conj_eq_iff_real.mp he
  by_cases h : B - conj C = 0
  · exact ⟨1, one_ne_zero, aux 1 (by rw [h, zero_mul, map_zero])⟩
  · exact ⟨conj (B - conj C), (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h,
      aux _ (by rw [Complex.mul_conj, Complex.conj_ofReal])⟩

private lemma rotation_coeffs (D B C : ℂ) (hd : D ≠ 0) :
    ∃ a b : ℂ, conj a = a ∧ a*a + conj b*b = 1 ∧
      (a*a - conj b*b)*D + 2*a*(B*b + C*conj b) = 0 := by
  obtain ⟨y, hy, t, ht⟩ := phase (B / D) (C / D)
  have he : B*y + C*conj y = t*D := by
    field_simp at ht
    linear_combination ht
  let x := Real.sqrt (t^2 + Complex.normSq y) - t
  have hy' := Complex.normSq_pos.mpr hy
  have hx : x*x - Complex.normSq y + 2*x*t = 0 := by
    dsimp [x]
    nlinarith [Real.sq_sqrt (show 0 ≤ t^2 + Complex.normSq y by positivity)]
  let s := Real.sqrt (x^2 + Complex.normSq y)
  have hs : s^2 = x^2 + Complex.normSq y := Real.sq_sqrt (by positivity)
  have hs' : (s : ℂ) ≠ 0 := by dsimp [s]; positivity
  have hsC : (s : ℂ)^2 = (x : ℂ)^2 + conj y*y := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hs
  have hxC : (x : ℂ)*x - conj y*y + 2*x*t = 0 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hx
  refine ⟨(x : ℂ)/s, y/s, by simp, ?_, ?_⟩
  · rw [map_div₀, Complex.conj_ofReal]
    field_simp
    linear_combination -hsC
  · rw [map_div₀, Complex.conj_ofReal]
    field_simp
    linear_combination D * hxC + 2 * (x : ℂ) * he

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}

/-- A complex plane rotation supported on columns i and j. -/
private def plane (i j : ι) (a b : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun k l =>
    if l = i then (if k = i then a else 0) + (if k = j then b else 0)
    else if l = j then (if k = i then -conj b else 0) + (if k = j then a else 0)
    else if k = l then 1 else 0

private lemma right (i j : ι) (a b : ℂ) (M : Matrix ι ι ℂ)
    (k l : ι) :
    (M * plane i j a b) k l =
      if l = i then M k i * a + M k j * b
      else if l = j then M k i * -conj b + M k j * a
      else M k l := by
  by_cases hl : l = i
  · simp [hl, mul_apply, plane, mul_add, mul_ite, Finset.sum_add_distrib]
  by_cases hn : l = j
  · subst l; simp [hl, mul_apply, plane, mul_add, mul_ite, Finset.sum_add_distrib]
  simp [hl, hn, mul_apply, plane, mul_ite]

private lemma left (i j : ι) (a b : ℂ) (ha : conj a = a)
    (M : Matrix ι ι ℂ) (k l : ι) :
    ((plane i j a b)ᴴ * M) k l =
      if k = i then a * M i l + conj b * M j l
      else if k = j then -b * M i l + a * M j l
      else M k l := by
  have h := congrArg (conj : ℂ → ℂ) (right i j a b Mᴴ l k)
  change (Mᴴ * plane i j a b)ᴴ k l = _ at h
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  split_ifs at h ⊢ <;>
    simpa [Complex.star_def, ha, mul_comm] using h

private lemma plane_mem (hij : i ≠ j) (a b : ℂ) (ha : conj a = a)
    (hu : a*a + conj b*b = 1) : plane i j a b ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext k l
  rw [left i j a b ha]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l; simpa [plane, hij, hij.symm] using hu
    by_cases hl' : l = j
    · subst l; simp [plane, hij, hij.symm, one_apply]; ring
    simp [plane, hl, hl', Ne.symm hl, Ne.symm hl', one_apply]
  by_cases hk' : k = j
  · subst k
    by_cases hl : l = i
    · subst l; simp [plane, hij, hij.symm, one_apply]; ring
    by_cases hl' : l = j
    · subst l; simp [plane, hij, hij.symm]; linear_combination hu
    simp [plane, hl, hl', Ne.symm hl, Ne.symm hl', one_apply]
  by_cases hl : l = i
  · subst l; simp [plane, hk, hk', one_apply]
  by_cases hl' : l = j
  · subst l; simp [plane, hk, hk', hij.symm, one_apply]
  simp [plane, hk, hk', hl, hl', one_apply]

private def energy (M : Matrix ι ι ℂ) : ℝ := ∑ k, Complex.normSq (M k k)

private lemma leftT (i j : ι) (a b : ℂ)
    (M : Matrix ι ι ℂ) (k l : ι) :
    ((plane i j a b)ᵀ * M) k l =
      if k = i then M i l * a + M j l * b
      else if k = j then M i l * -conj b + M j l * a
      else M k l := by
  have h := right i j a b Mᵀ l k
  change ((plane i j a b)ᵀ * M)ᵀ l k = _
  rw [transpose_mul, transpose_transpose]
  exact h

private lemma pair (a b : ℂ) (ha : conj a = a) (hu : a*a + conj b*b = 1) (x y : ℂ) :
    Complex.normSq (x*a + y*b) + Complex.normSq (x*(-conj b) + y*a) =
      Complex.normSq x + Complex.normSq y := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, map_add, map_mul,
    map_neg, ha, Complex.conj_conj]
  linear_combination (conj x*x + conj y*y)*hu

/-- Each of the two rotations preserves the sum of squared moduli of the four entries
on the selected principal block. -/
private lemma block_energy (A : Matrix ι ι ℂ) (hij : i ≠ j)
    (a b : ℂ) (ha : conj a = a) (hu : a*a + conj b*b = 1) :
    let R := plane i j a b
    let T := Rᵀ * A * R
    Complex.normSq (T i i) + Complex.normSq (T i j) +
      (Complex.normSq (T j i) + Complex.normSq (T j j)) =
    Complex.normSq (A i i) + Complex.normSq (A j i) +
      (Complex.normSq (A i j) + Complex.normSq (A j j)) := by
  let S := (plane i j a b)ᵀ * A
  have r0 (k : ι) :
      Complex.normSq ((S * plane i j a b) k i) + Complex.normSq ((S * plane i j a b) k j) =
        Complex.normSq (S k i) + Complex.normSq (S k j) := by
    simp only [right, if_neg hij.symm, if_true]
    exact pair a b ha hu _ _
  have l0 (k : ι) : Complex.normSq (S i k) + Complex.normSq (S j k) =
        Complex.normSq (A i k) + Complex.normSq (A j k) := by
    simp only [S, leftT, if_neg hij.symm, if_true]
    exact pair a b ha hu _ _
  dsimp only
  exact (congrArg₂ (· + ·) (r0 i) (r0 j)).trans
    ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (l0 i) (l0 j)))

/-- A nonzero off-diagonal entry can be removed by a plane congruence, strictly
increasing the sum of squared moduli on the diagonal. -/
private lemma improve (A : Matrix ι ι ℂ) (hs : Aᵀ = A) (hij : i ≠ j) (h : A i j ≠ 0) :
    ∃ R ∈ unitaryGroup ι ℂ, energy A < energy (Rᵀ * A * R) := by
  have he : A j i = A i j := congrArg (fun M => M i j) hs
  obtain ⟨a,b,ha,hu,hd⟩ := rotation_coeffs (A i j) (A j j / 2) (-A i i / 2) h
  let R := plane i j a b
  let T := Rᵀ * A * R
  have h₁ : T i j = 0 := by
    simp only [T, R, right, leftT, if_neg hij.symm, if_true, he]
    linear_combination hd
  have h₂ : T j i = 0 := by
    simp only [T, R, right, leftT, if_neg hij.symm, if_true, he]
    linear_combination hd
  have hsum := block_energy A hij a b ha hu
  dsimp only at hsum
  change Complex.normSq (T i i) + Complex.normSq (T i j) +
      (Complex.normSq (T j i) + Complex.normSq (T j j)) = _ at hsum
  rw [h₁, h₂, he, map_zero] at hsum
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, Complex.normSq (T k k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, Complex.normSq (A k k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp only [T, R, right, leftT, if_neg hk.1, if_neg hk.2]
  refine ⟨R, plane_mem hij a b ha hu, ?_⟩
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  change energy A < energy T
  unfold energy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj,
      ← Finset.sum_erase_add _ (fun k => Complex.normSq (T k k)) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj, hrest]
  linarith [Complex.normSq_pos.mpr h]

open scoped Matrix.Norms.Elementwise in
private lemma compact_unitaries :
    IsCompact (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  apply (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset
  · have h : Continuous (fun A : Matrix ι ι ℂ => A * Aᴴ) :=
      continuous_id.matrix_mul continuous_id.matrix_conjTranspose
    have e : (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
        {A : Matrix ι ι ℂ | A * Aᴴ = 1} :=
      Set.ext fun A => mem_unitaryGroup_iff (A := A)
    rw [e]
    exact isClosed_eq h continuous_const
  · intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hA

/-- A complex symmetric matrix admits a diagonal unitary congruence. Its diagonal
coefficients may have arbitrary phases. -/
theorem diagonalize {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hs : Aᵀ = A) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∃ z : ι → ℂ, A = U * diagonal z * Uᵀ := by
  have hc : Continuous (fun Q : Matrix ι ι ℂ => Qᵀ * A * Q) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
  have he : Continuous (fun Q : Matrix ι ι ℂ => energy (Qᵀ * A * Q)) :=
    continuous_finsetSum _ fun k _ => Complex.continuous_normSq.comp (hc.matrix_elem k k)
  have hne : (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)).Nonempty :=
    ⟨1, (unitaryGroup ι ℂ).one_mem⟩
  obtain ⟨Q, hQ, hm⟩ := compact_unitaries.exists_isMaxOn hne he.continuousOn
  have hd : (Qᵀ * A * Q).IsDiag := by
    intro i j hij
    by_contra h
    have hsym : (Qᵀ * A * Q)ᵀ = Qᵀ * A * Q := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
    obtain ⟨R,hR,hlt⟩ := improve _ hsym hij h
    have hmax : energy ((Q * R)ᵀ * A * (Q * R)) ≤ energy (Qᵀ * A * Q) :=
      hm ((unitaryGroup ι ℂ).mul_mem hQ hR)
    exact hlt.not_ge (by simpa only [transpose_mul, Matrix.mul_assoc] using hmax)
  have h₁ : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.mp hQ
  have h₂ : Q * Qᴴ = 1 := mem_unitaryGroup_iff.mp hQ
  refine ⟨(Qᴴ)ᵀ, ?_, ?_, (Qᵀ * A * Q).diag, ?_⟩
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
      ← transpose_mul, h₁, transpose_one]
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
      ← transpose_mul, h₂, transpose_one]
  · rw [hd.diagonal_diag, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul, h₂, transpose_one, Matrix.one_mul, Matrix.mul_assoc, h₂, Matrix.mul_one]

end WTakagi
end

open Matrix WernerTwoCopy
open scoped Matrix ComplexOrder
noncomputable section
namespace WKy

variable {ι : Type} [Fintype ι]

private lemma frob_trace (X : Matrix ι ι ℂ) :
    frobSq X = (Xᴴ * X).trace.re := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  rw [Finset.sum_comm]

private lemma trace_cs (X Y : Matrix ι ι ℂ) :
    (Xᴴ * Y).trace.re ^ 2 ≤ frobSq X * frobSq Y := by
  rw [Matrix.trace_mul_comm, mul_comm (frobSq X)]
  calc
    _ ≤ ‖(Y * Xᴴ).trace‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    _ = ‖∑ p : ι × ι, Y p.1 p.2 * star (X p.1 p.2)‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    _ ≤ (∑ p : ι × ι, ‖Y p.1 p.2 * star (X p.1 p.2)‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa only [Fintype.sum_prod_type, norm_mul, norm_star, frobSq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : ι × ι => ‖Y p.1 p.2‖) (fun p => ‖X p.1 p.2‖)

variable [DecidableEq ι]

/-- Projection onto the support of CC*. -/
private lemma proj (C : Matrix ι ι ℂ) :
    ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P * P = P ∧ P * C = C ∧ P.trace.re = C.rank := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian
  let V : Matrix ι ι ℂ := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  let d : ι → ℂ := fun i => if h.eigenvalues i ≠ 0 then 1 else 0
  let D := diagonal d
  have hD : Dᴴ = D := by
    unfold D
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp [d]
  have hDD : D * D = D := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp [d]
  have hA : C * Cᴴ = V * diagonal (fun i => (h.eigenvalues i : ℂ)) * Vᴴ := by
    have ha := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at ha
    exact ha
  have he : D * diagonal (fun i => (h.eigenvalues i : ℂ)) =
      diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : h.eigenvalues i = 0 <;> simp [d, hi]
  refine ⟨V * D * Vᴴ, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc (V * D), ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, hv,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V D D, hDD]
  · apply sub_eq_zero.mp
    conv_lhs => rhs; rw [← Matrix.one_mul C]
    rw [← Matrix.sub_mul, ← Matrix.mul_self_mul_conjTranspose_eq_zero, Matrix.sub_mul,
      Matrix.one_mul, sub_eq_zero, hA, Matrix.mul_assoc (V * D), ← Matrix.mul_assoc Vᴴ,
      ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V D, he]
  · rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul, ← Matrix.rank_self_mul_conjTranspose C,
      h.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Matrix.trace_diagonal,
      Complex.re_sum]
    simp only [d, apply_ite Complex.re, Complex.one_re, Complex.zero_re, ← Finset.sum_filter]
    simp

/-- A projector has diagonal entries between zero and one. -/
private lemma diag_bound (P : Matrix ι ι ℂ) (hs : Pᴴ = P) (hi : P * P = P) (i : ι) :
    0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
  have nonneg (B : Matrix ι ι ℂ) (hb : Bᴴ * B = B) : 0 ≤ (B i i).re := by
    have bp := Matrix.posSemidef_conjTranspose_mul_self B
    rw [hb] at bp
    exact (bp.diag_nonneg (i := i)).1
  refine ⟨nonneg P (by rw [hs, hi]), ?_⟩
  have h := nonneg (1 - P) (by
    rw [conjTranspose_sub, conjTranspose_one, hs, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero])
  simpa using h

/-- A distribution with at most two units of mass and individual weights
at most one is dominated by the sum of the two largest values. -/
private lemma top (hcard : 2 ≤ Fintype.card ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ i j : ι, i ≠ j ∧ ∀ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ∑ i, w i ≤ 2 → ∑ i, w i * f i ≤ f i + f j := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ f
    (by rw [← Finset.card_pos, Finset.card_univ]; omega)
  obtain ⟨j, hj, hsec⟩ := Finset.exists_max_image (Finset.univ.erase i) f
    (by rw [← Finset.card_pos, Finset.card_erase_of_mem hi, Finset.card_univ]; omega)
  refine ⟨i, j, (Finset.mem_erase.mp hj).1.symm, ?_⟩
  intro w hw hsum
  have key : ∀ k, w k * f k ≤ w k * f j + (if k = i then f i - f j else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [if_pos rfl]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw i).2)
        (sub_nonneg.mpr (hmax j (Finset.mem_univ j)))]
    · rw [if_neg hki, add_zero]
      exact mul_le_mul_of_nonneg_left (hsec k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
        (hw k).1
  refine le_trans (Finset.sum_le_sum fun k _ => key k) ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  linarith [mul_le_mul_of_nonneg_right hsum (hf j)]

private lemma congr_ip (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (X Y : Matrix ι ι ℂ) :
    ((U * X * Uᵀ)ᴴ * (U * Y * Uᵀ)).trace = (Xᴴ * Y).trace := by
  have ht : Uᵀ * Uᵀᴴ = 1 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose] using congrArg Matrix.transpose hu
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc Uᵀ,
    ht, Matrix.one_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu,
    Matrix.one_mul]

private lemma mono_frob (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (P : Matrix ι ι ℂ)
    (hs : Pᴴ = P) (hi : P * P = P) (z : ι → ℂ) :
    frobSq (P * (U * diagonal z * Uᵀ)) =
      ∑ i, ((Uᴴ * P * U) i i).re * ‖z i‖ ^ 2 := by
  have ht : Uᵀ * Uᵀᴴ = 1 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose] using congrArg Matrix.transpose hu
  rw [frob_trace, ← Matrix.mul_assoc P, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, ← Matrix.mul_assoc Uᵀ, ht, Matrix.one_mul]
  have h : (P * (U * diagonal z))ᴴ * (P * (U * diagonal z)) =
      (diagonal z)ᴴ * (Uᴴ * P * U) * diagonal z := by
    rw [conjTranspose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hi,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.diagonal_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (star _), mul_assoc, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

private lemma attain (U : Matrix ι ι ℂ) (i : ι) (t : ℂ) :
    ∃ x : ι → ℂ, vecMulVec x x = U * single i i t * Uᵀ := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < (2 : ℕ) by decide)
  refine ⟨fun k => c * U k i, ?_⟩
  apply Matrix.ext
  intro a b
  simp [vecMulVec, Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul, ite_and, ← hc]
  ring

/-- The best rank-two truncation of a unitary congruence can be taken as a sum
of two symmetric outer products. The test matrix C need not be symmetric. -/
theorem approx (hcard : 2 ≤ Fintype.card ι) (U : Matrix ι ι ℂ)
    (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) (z : ι → ℂ) (C : Matrix ι ι ℂ) (hc : C.rank ≤ 2) :
    ∃ x y : ι → ℂ, let A := U * diagonal z * Uᵀ
                    let M := vecMulVec x x + vecMulVec y y
                    ((Cᴴ * A).trace.re)^2 ≤ frobSq C * frobSq M ∧
                      (Mᴴ * A).trace.re = frobSq M := by
  let A := U * diagonal z * Uᵀ
  obtain ⟨i, j, hij, hmax⟩ := top hcard (fun k => ‖z k‖ ^ 2) (fun _ => sq_nonneg _)
  obtain ⟨P, hs, hi, hp, htr⟩ := proj C
  let Q := Uᴴ * P * U
  have qs : Qᴴ = Q := by
    unfold Q
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hs, Matrix.mul_assoc]
  have qi : Q * Q = Q := by
    unfold Q
    rw [Matrix.mul_assoc (Uᴴ * P), ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hu',
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ P P, hi]
  have qt : ∑ k, (Q k k).re ≤ 2 := by
    have ht : Q.trace.re ≤ 2 := by
      unfold Q
      rw [Matrix.trace_mul_cycle, hu', Matrix.one_mul, htr]
      exact_mod_cast hc
    simpa [Matrix.trace, Complex.re_sum] using ht
  have bound : frobSq (P * A) ≤ ‖z i‖ ^ 2 + ‖z j‖ ^ 2 := by
    rw [mono_frob U hu P hs hi]
    exact hmax (fun k => (Q k k).re) (diag_bound Q qs qi) qt
  let B := single i i (z i) + single j j (z j)
  obtain ⟨x, hx⟩ := attain U i (z i)
  obtain ⟨y, hy⟩ := attain U j (z j)
  let M := vecMulVec x x + vecMulVec y y
  have hm : M = U * B * Uᵀ := by
    unfold M B
    rw [hx, hy, Matrix.mul_add, Matrix.add_mul]
  have hnorm : frobSq M = ‖z i‖ ^ 2 + ‖z j‖ ^ 2 := by
    rw [hm, frob_trace, congr_ip U hu]
    unfold B
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul]
    simp [hij, hij.symm, Complex.conj_mul',
      ← Complex.ofReal_pow]
  refine ⟨x, y, ?_, ?_⟩
  · change (Cᴴ * A).trace.re ^ 2 ≤ frobSq C * frobSq M
    have he : Cᴴ * (P * A) = Cᴴ * A := by
      have hcp := congrArg Matrix.conjTranspose hp
      rw [conjTranspose_mul, hs] at hcp
      rw [← Matrix.mul_assoc, hcp]
    rw [← he, hnorm]
    exact (trace_cs C (P * A)).trans
      (mul_le_mul_of_nonneg_left bound (by unfold frobSq; positivity))
  · change (Mᴴ * (U * diagonal z * Uᵀ)).trace.re = frobSq M
    rw [hnorm, hm, congr_ip U hu]
    unfold B
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul]
    simp [Complex.conj_mul', ← Complex.ofReal_pow]

end WKy
end

open Matrix Werner2Copy
open scoped Matrix ComplexOrder

noncomputable section
namespace WFlip
variable {d : ℕ}

private def asVec (M : Matrix (Fin d) (Fin d) ℂ) : Fin d × Fin d → ℂ :=
  fun p => M p.1 p.2

private lemma contract24 (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (asVec X1) (asVec X2)) ⬝ᵥ flip24 (tensor (asVec Y1) (asVec Y2)) =
      trace (X1ᴴ * Y1 * X2ᴴ * Y2) := by
  rw [Matrix.mul_assoc (X1ᴴ * Y1) X2ᴴ Y2]
  simp only [dotProduct, Pi.star_apply, tensor, flip24, asVec, Fintype.sum_prod_type,
    star_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul_sum]
  conv_rhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private lemma positive_trace (X : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma square_trace (X : Matrix (Fin d) (Fin d) ℂ) :
    -(Xᴴ * X).trace.re ≤ (X * X).trace.re := by
  have h := positive_trace (X + Xᴴ)
  have hh : (Xᴴ * Xᴴ).trace.re = (X * X).trace.re := by
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, Matrix.add_mul,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re, hh, Matrix.trace_mul_comm X Xᴴ] at h
  linarith

private lemma gram_trace (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).trace = (Y * Yᴴ * (X * Xᴴ)).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

private lemma mixed_lb (X Y : Matrix (Fin d) (Fin d) ℂ) :
    -(Y * Yᴴ * (X * Xᴴ)).trace.re ≤ (Xᴴ * Y * Xᴴ * Y).trace.re := by
  rw [← gram_trace, Matrix.mul_assoc (Xᴴ * Y) Xᴴ Y]
  exact square_trace (Xᴴ * Y)

private lemma gram_diag (X : Matrix (Fin d) (Fin d) ℂ) :
    (Xᴴ * X * Xᴴ * X).trace = (X * Xᴴ * (X * Xᴴ)).trace := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    using gram_trace X X

private lemma sum_nonneg (X Y : Matrix (Fin d) (Fin d) ℂ) :
    let v := tensor (asVec X) (asVec X) + tensor (asVec Y) (asVec Y)
    0 ≤ (star v ⬝ᵥ flip24 v).re := by
  have h := positive_trace (X * Xᴴ - Y * Yᴴ)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re] at h
  have ha (a b : V4 d) : flip24 (a + b) = flip24 a + flip24 b := rfl
  dsimp only
  simp only [ha, star_add, add_dotProduct, dotProduct_add, contract24, Complex.add_re, gram_diag]
  linarith only [h, mixed_lb X Y, mixed_lb Y X]

theorem bound {d : ℕ} (x y : Fin d × Fin d → ℂ) :
    let v := Werner2Copy.tensor x x + Werner2Copy.tensor y y
    (star v ⬝ᵥ Werner2Copy.Qproj v).re ≤ WernerTwoCopy.vecNormSq v / 2 := by
  intro v
  have h : Qproj v = (1 / 2 : ℂ) • (v - flip24 v) := by
    funext p
    rcases p with ⟨⟨a,b⟩,c,e⟩
    simp only [Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, flip13,
      flip24, v, Pi.add_apply, tensor]
    ring
  have hpos : 0 ≤ (star v ⬝ᵥ flip24 v).re :=
    sum_nonneg (Matrix.of fun a b => x (a,b)) (Matrix.of fun a b => y (a,b))
  have hv : (star v ⬝ᵥ v).re = WernerTwoCopy.vecNormSq v := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, WernerTwoCopy.vecNormSq]
  rw [h, dotProduct_smul, smul_eq_mul, dotProduct_sub, Complex.mul_re, Complex.sub_re, hv]
  norm_num
  linarith

end WFlip
end

open Matrix WernerTwoCopy Werner2Copy
open scoped ComplexOrder
noncomputable section
namespace WProject

variable {d : ℕ}
abbrev Idx (d : ℕ) := Fin d × Fin d
abbrev Grid (d : ℕ) := Idx d × Idx d

private def rFlip : Grid d ≃ Grid d where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def cFlip : Grid d ≃ Grid d where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma symm (ψ : V4 d) : (coeff1234 (Qproj ψ))ᵀ = coeff1234 (Qproj ψ) := by
  ext i j
  simp only [coeff1234, transpose_apply, of_apply, Qproj, projA13, projA24, flip13, flip24,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

lemma projected (v ψ : V4 d) :
    star (Qproj v) ⬝ᵥ Qproj ψ = star v ⬝ᵥ Qproj ψ := by
  let g (p : Grid d) := star (v p) * Qproj ψ p
  calc
    _ = ∑ p, (g p + g ((Equiv.prodComm _ _) p) + g (rFlip p) + g (cFlip p)) / 4 := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨⟨a,b⟩,c,e⟩ -
      simp only [g, Pi.star_apply, Qproj, projA13, projA24, flip13, flip24, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Equiv.prodComm_apply, Prod.swap_prod_mk, rFlip, cFlip,
        Equiv.coe_fn_mk, Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, map_sub]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp, Equiv.sum_comp]
      change _ = ∑ p, g p
      ring

theorem inner_coeff (v w : V4 d) :
    ((coeff1234 v)ᴴ * coeff1234 w).trace = star v ⬝ᵥ w := by
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, coeff1234,
    of_apply, dotProduct, Pi.star_apply, Fintype.sum_prod_type (α₁ := Idx d) (α₂ := Idx d)]
  exact Finset.sum_comm

lemma norm_coeff (v : V4 d) : frobSq (coeff1234 v) = vecNormSq v := by
  unfold frobSq vecNormSq
  conv_rhs => rw [Fintype.sum_prod_type]
  rfl

lemma inner_self (v : V4 d) : (star v ⬝ᵥ v).re = vecNormSq v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re, vecNormSq]

lemma square (v w : V4 d) :
    4 * (star v ⬝ᵥ w).re ≤ 4 * (star v ⬝ᵥ v).re + (star w ⬝ᵥ w).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (2*(v i).re - (w i).re), sq_nonneg (2*(v i).im - (w i).im)]

end WProject
end

open Matrix WernerTwoCopy Werner2Copy
open scoped ComplexOrder
namespace WProject

theorem upper {d : ℕ} (hd : 2 ≤ d) (ψ : V4 d) (hc : (coeff1234 ψ).rank ≤ 2) :
    (star ψ ⬝ᵥ Qproj ψ).re ≤ vecNormSq ψ / 2 := by
  obtain ⟨U,hu,hu',z,he⟩ := WTakagi.diagonalize _ (symm ψ)
  have hcard : 2 ≤ Fintype.card (Fin d × Fin d) := by simp; nlinarith
  obtain ⟨x,y,h⟩ := WKy.approx hcard U hu hu' z (coeff1234 ψ) hc
  dsimp only at h
  let v := Werner2Copy.tensor x x + Werner2Copy.tensor y y
  have hm : vecMulVec x x + vecMulVec y y = coeff1234 v := rfl
  rw [← he, hm, inner_coeff, inner_coeff, norm_coeff, norm_coeff] at h
  have ht : (star v ⬝ᵥ Qproj v).re ≤ vecNormSq v / 2 := WFlip.bound x y
  have hs := square (Qproj v) (Qproj ψ)
  rw [projected, projected, projected, h.2] at hs
  have hv : 2 * vecNormSq v ≤ (star ψ ⬝ᵥ Qproj ψ).re := by linarith
  have hn : 0 ≤ vecNormSq ψ := by unfold vecNormSq; positivity
  by_contra! hgt
  have hp : 0 < (star ψ ⬝ᵥ Qproj ψ).re := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hv hn, h.1]

end WProject

open Matrix Werner2Copy
open scoped Matrix ComplexOrder

noncomputable section
namespace WKernel
variable {d : ℕ}

theorem uv (V W : KSp d) (i j : Fin 2) :
    ((UV V)ᴴ * UV W) i j = trace ((V i)ᴴ * W j) := by
  simp only [UV, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem orth (V : KSp d) (h : IsHSOrthonormal V) : (UV V)ᴴ * UV V = 1 := by
  apply Matrix.ext
  intro i j
  rw [uv, h, Matrix.one_apply]

theorem uv_trace (V W : KSp d) : trace ((UV V)ᴴ * UV W) = innerK V W := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, uv, innerK]

theorem adj (V W Z : KSp d) : innerK (SOp V W) Z = innerK W (SOpAdj V Z) := by
  unfold innerK
  rw [Fin.sum_univ_two]
  change trace ((∑ i, (V i)ᴴ * W i)ᴴ * Z 0) + trace ((∑ i, W i * (V i)ᴴ)ᴴ * Z 1) = _
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.sum_mul, Matrix.trace_sum, SOpAdj, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle (W i)ᴴ (Z 1) (V i)]

def G (R S V W : KSp d) : ℂ :=
  (1 / 4 : ℂ) * (trace ((UV R)ᴴ * UV V) * trace ((UV S)ᴴ * UV W) +
    trace ((UV R)ᴴ * UV W * ((UV S)ᴴ * UV V)) - innerK (SOp V R) (SOp S W))

private lemma s_expand (R S V W : KSp d) :
    innerK (SOp V R) (SOp S W) = ∑ i, ∑ j,
      (trace ((R i)ᴴ * W j * (S j)ᴴ * V i) + trace ((R i)ᴴ * V i * (S j)ᴴ * W j)) := by
  unfold innerK
  rw [Fin.sum_univ_two]
  change trace ((∑ i, (V i)ᴴ * R i)ᴴ * (∑ j, (S j)ᴴ * W j)) +
    trace ((∑ i, R i * (V i)ᴴ)ᴴ * (∑ j, W j * (S j)ᴴ)) = _
  rw [add_comm]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_cycle ((R i)ᴴ * W j) (S j)ᴴ (V i)]
  simp only [Matrix.mul_assoc]

def asVec (M : Matrix (Fin d) (Fin d) ℂ) : Fin d × Fin d → ℂ :=
  fun p => M p.1 p.2

lemma contract24 (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (asVec X1) (asVec X2)) ⬝ᵥ flip24 (tensor (asVec Y1) (asVec Y2)) =
      trace (X1ᴴ * Y1 * X2ᴴ * Y2) := by
  rw [Matrix.mul_assoc (X1ᴴ * Y1) X2ᴴ Y2]
  simp only [dotProduct, Pi.star_apply, tensor, flip24, asVec, Fintype.sum_prod_type,
    star_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul_sum]
  conv_rhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring

lemma contract (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (asVec X1) (asVec X2)) ⬝ᵥ tensor (asVec Y1) (asVec Y2) =
      trace (X1ᴴ * Y1) * trace (X2ᴴ * Y2) := by
  have e (X Y : Matrix (Fin d) (Fin d) ℂ) :
      trace (Xᴴ * Y) = star (asVec X) ⬝ᵥ asVec Y := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, asVec, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [e, e]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, tensor, star_mul]
  ring

def block (R S : KSp d) (i j : Fin 2) : V4 d :=
  Qproj (tensor (asVec (R i)) (asVec (S j)))

lemma block_symm (R S : KSp d) (i j : Fin 2) : block R S i j = block S R j i := by
  funext p
  rcases p with ⟨⟨a,b⟩,c,e⟩
  simp only [block, Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, flip13,
    flip24, tensor]
  ring

lemma block_inner (R S V W : KSp d) (i j : Fin 2) :
    star (block R S i j) ⬝ᵥ block V W i j =
    (1 / 4 : ℂ) * (trace ((R i)ᴴ * V i) * trace ((S j)ᴴ * W j) +
      trace ((R i)ᴴ * W j) * trace ((S j)ᴴ * V i) -
      (trace ((R i)ᴴ * W j * (S j)ᴴ * V i) + trace ((R i)ᴴ * V i * (S j)ᴴ * W j))) := by
  have h (x y : Fin d × Fin d → ℂ) : Qproj (tensor x y) =
      (1 / 4 : ℂ) • ((tensor x y + tensor y x) -
        (flip24 (tensor y x) + flip24 (tensor x y))) := by
    funext p
    rcases p with ⟨⟨a,b⟩,c,e⟩
    simp only [Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, flip13,
      flip24, Pi.add_apply, tensor]
    ring
  unfold block
  rw [WProject.projected, h, dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_add,
    dotProduct_add, contract, contract, contract24, contract24]

lemma blocks (R S V W : KSp d) :
    (∑ i, ∑ j, star (block R S i j) ⬝ᵥ block V W i j) = G R S V W := by
  have hp : trace ((UV R)ᴴ * UV W * ((UV S)ᴴ * UV V)) =
      ∑ i, ∑ j, trace ((R i)ᴴ * W j) * trace ((S j)ᴴ * V i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [uv]
  rw [G, hp, s_expand, uv_trace, uv_trace, innerK, innerK, Finset.sum_mul_sum]
  simp only [block_inner, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

lemma Gswap (R S V W : KSp d) : G R S V W = G S R W V := by
  rw [← blocks, ← blocks, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [block_symm R S, block_symm V W]

private def pack (f : Fin 2 → Fin 2 → V4 d) (ξ : Fin 2 × Fin 2 → ℂ) : V4 d :=
  ∑ i, ∑ j, ξ (i,j) • f i j

private lemma qpack (V W : KSp d) (ξ : Fin 2 × Fin 2 → ℂ) :
    Qproj (Matrix.kronecker (UV V) (UV W) *ᵥ ξ) = pack (block V W) ξ := by
  funext p
  rcases p with ⟨⟨a,b⟩,c,e⟩
  simp only [pack, block, Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    flip13, flip24, tensor, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply,
    UV, asVec, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma qv_pack (V : KSp d) : QV V = pack (block V V) := by
  funext ξ
  exact qpack V V ξ

private lemma dq_pack (V W : KSp d) :
    DQ V W = pack (fun i j => block V W i j + block W V i j) := by
  have h (u v : V4 d) : Qproj (u + v) = Qproj u + Qproj v := by
    funext p
    simp only [Qproj, projA13, projA24, flip13, flip24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.add_apply]
    ring
  funext ξ
  unfold DQ
  rw [Matrix.add_mulVec, h, qpack, qpack, add_comm]
  simp only [pack, smul_add, Finset.sum_add_distrib]

private lemma pack0 (f : Fin 2 → Fin 2 → V4 d) : pack f (symBasis 0) = f 0 0 := by
  simp [pack, symBasis, Fin.sum_univ_two]

private lemma pack2 (f : Fin 2 → Fin 2 → V4 d) : pack f (symBasis 2) = f 1 1 := by
  simp [pack, symBasis, Fin.sum_univ_two]

private lemma pack1 (f : Fin 2 → Fin 2 → V4 d) (hf : f 1 0 = f 0 1) :
    pack f (symBasis 1) = (Real.sqrt 2 : ℂ) • f 0 1 := by
  have h : (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
    have hp : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
    field_simp
    linear_combination -hp
  simp [pack, symBasis, Fin.sum_univ_two, hf, ← add_smul, h]

private lemma pack_inner (f g : Fin 2 → Fin 2 → V4 d)
    (hf : f 1 0 = f 0 1) (hg : g 1 0 = g 0 1) :
    hsInnerSym (pack f) (pack g) = ∑ i, ∑ j, star (f i j) ⬝ᵥ g i j := by
  have hp : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  rw [hsInnerSym, Fin.sum_univ_three, pack0, pack0, pack2, pack2, pack1 f hf, pack1 g hg,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq, hp]
  simp only [Fin.sum_univ_two, hf, hg]
  ring

private lemma mixed_symm (V W : KSp d) :
    block V W 1 0 + block W V 1 0 = block V W 0 1 + block W V 0 1 := by
  rw [block_symm V W 1 0, block_symm W V 1 0, add_comm]

theorem dd (V W : KSp d) :
    hsInnerSym (DQ V W) (DQ V W) = 2 * (G V W V W + G W V V W) := by
  rw [dq_pack, pack_inner _ _ (mixed_symm V W) (mixed_symm V W)]
  simp only [star_add, add_dotProduct, dotProduct_add, Finset.sum_add_distrib, blocks]
  rw [Gswap V W W V, Gswap W V W V]
  ring

theorem kernel (V V' : KSp d) : hsInnerSym (QV V) (QV V') =
    (1 / 4 : ℂ) * ((trace ((UV V)ᴴ * UV V')) ^ 2 + trace (((UV V)ᴴ * UV V') ^ 2) -
      innerK (SOp V' V) (SOp V V')) := by
  rw [qv_pack, qv_pack, pack_inner _ _ (block_symm V V 1 0) (block_symm V' V' 1 0), blocks,
    G, sq, sq]

theorem first (V V' W : KSp d) : hsInnerSym (QV V) (DQ V' W) =
    (1 / 2 : ℂ) * (trace ((UV V)ᴴ * UV V') * trace ((UV V)ᴴ * UV W) +
      trace ((UV V)ᴴ * UV V' * ((UV V)ᴴ * UV W)) - innerK (SOp V' V) (SOp V W)) := by
  rw [qv_pack, dq_pack, pack_inner _ _ (block_symm V V 1 0) (mixed_symm V' W)]
  simp only [dotProduct_add, Finset.sum_add_distrib, blocks]
  rw [Gswap V V W V', G, Matrix.trace_mul_comm ((UV V)ᴴ * UV W) ((UV V)ᴴ * UV V')]
  ring

end WKernel
end

open Matrix WernerTwoCopy Werner2Copy
open scoped ComplexOrder
noncomputable section
namespace WDerivative
open WKernel

variable {d : ℕ}

private lemma matrix_norm {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    trace (Xᴴ * X) = (frobSq X : ℂ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', frobSq, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.sum_comm]

private lemma k_norm (W : KSp d) : innerK W W = (normSqK W : ℂ) := by
  simp only [innerK, matrix_norm, normSqK, Complex.ofReal_sum]

private lemma hs_norm (T : (Fin 2 × Fin 2 → ℂ) → V4 d) :
    (hsNormSqSym T : ℂ) = hsInnerSym T T := by
  simp only [hsNormSqSym, hsInnerSym, vecNormSq, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

private lemma g_mixed (V W : KSp d) (hVo : IsHSOrthonormal V) (hW : innerK V W = 0) :
    4 * G W V V W = normSqK W - innerK W (SOpAdj V (SOp V W)) := by
  rw [G, orth V hVo, Matrix.mul_one, uv_trace V W, hW, uv_trace W W, k_norm, adj]
  ring

private lemma g_diag (V W : KSp d) (hVo : IsHSOrthonormal V) :
    4 * G V W V W = 2 * normSqK W + frobSq ((UV V)ᴴ * UV W) -
      innerK (SOp V V) (SOp W W) := by
  have h : trace ((UV V)ᴴ * UV W * ((UV W)ᴴ * UV V)) = (frobSq ((UV V)ᴴ * UV W) : ℂ) := by
    rw [Matrix.trace_mul_comm, ← matrix_norm, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [G, orth V hVo, h, Matrix.trace_one, Fintype.card_fin, uv_trace, k_norm]
  norm_num
  ring

private lemma kv_form (V W : KSp d) (hW : innerK V W = 0) :
    innerK W ((2 : ℂ) • W - KV V W) = 2 * normSqK W - innerK W (SOpAdj V (SOp V W)) := by
  have hW' : innerK W V = 0 := by
    rw [← uv_trace] at hW ⊢
    have h := congrArg star hW
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, star_zero] at h
    exact h
  have hsub (Y Z : KSp d) : innerK W (Y - Z) = innerK W Y - innerK W Z := by
    simp only [innerK, Pi.sub_apply, Matrix.mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib]
  have hsmul (a : ℂ) (Y : KSp d) : innerK W (a • Y) = a * innerK W Y := by
    simp only [innerK, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.mul_sum]
  have hpr : projPerp V W = W := by simp [projPerp, projV, hW]
  rw [hsub, hsmul, k_norm, KV, hpr, projPerp, hsub, projV, hsmul, hW', mul_zero, sub_zero]

/-- The alternating tensor in the two input labels. -/
private def wedge (V W : KSp d) : V4 d :=
  tensor (asVec (V 0)) (asVec (W 1)) - tensor (asVec (V 1)) (asVec (W 0))

private lemma wedge_rank (V W : KSp d) : (coeff1234 (wedge V W)).rank ≤ 2 := by
  let B : Matrix (Fin 2) (Fin d × Fin d) ℂ := Matrix.of ![asVec (W 1), -asVec (W 0)]
  have h : coeff1234 (wedge V W) = UV V * B := by
    apply Matrix.ext
    intro x y
    simp [coeff1234, wedge, tensor, Matrix.mul_apply, Fin.sum_univ_two, UV, B, asVec, sub_eq_add_neg]
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using Matrix.rank_le_card_width (UV V)

private lemma wedge_norm (V W : KSp d) (hVo : IsHSOrthonormal V) :
    vecNormSq (wedge V W) = normSqK W := by
  rw [← WProject.inner_self]
  unfold IsHSOrthonormal at hVo
  have h : star (wedge V W) ⬝ᵥ wedge V W = innerK W W := by
    simp only [wedge, star_sub, sub_dotProduct, dotProduct_sub, contract, hVo, innerK,
      Fin.sum_univ_two]
    norm_num
    ring
  rw [h, k_norm, Complex.ofReal_re]

/-- Antisymmetrizing the input labels takes the difference of the same two
kernel sums whose sum appears in the second variation. -/
private lemma wedge_kernel (V W : KSp d) :
    star (wedge V W) ⬝ᵥ Qproj (wedge V W) = G V W V W - G W V V W := by
  have hw : Qproj (wedge V W) = block V W 0 1 - block V W 1 0 := by
    funext p
    simp only [wedge, block, Qproj, projA13, projA24, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      flip13, flip24]
    ring
  rw [← WProject.projected, hw, ← blocks, ← blocks]
  simp only [star_sub, sub_dotProduct, dotProduct_sub, Fin.sum_univ_two, block_symm W V]
  ring

private lemma dimension (V : KSp d) (hVo : IsHSOrthonormal V) : 2 ≤ d := by
  have h := (Matrix.rank_mul_le_right (UV V)ᴴ (UV V)).trans (Matrix.rank_le_card_height _)
  rw [orth V hVo, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  by_contra! h'
  have : d = 0 ∨ d = 1 := by omega
  rcases this with h0|h1
  · simp [h0] at h
  · simp [h1] at h

lemma formula (V W : KSp d) (hVo : IsHSOrthonormal V) (hW : innerK V W = 0) :
    (hsNormSqSym (DQ V W) : ℂ) = (1 / 2 : ℂ) *
      (3 * normSqK W + frobSq ((UV V)ᴴ * UV W) - innerK W (SOpAdj V (SOp V W)) -
        innerK (SOp V V) (SOp W W)) := by
  rw [hs_norm, dd]
  linear_combination (1 / 2 : ℂ) * g_diag V W hVo + (1 / 2 : ℂ) * g_mixed V W hVo hW

lemma bound (V W : KSp d) (hVo : IsHSOrthonormal V) (hW : innerK V W = 0) :
    hsNormSqSym (DQ V W) ≤ (innerK W ((2 : ℂ) • W - KV V W)).re := by
  have hu := WProject.upper (dimension V hVo) (wedge V W) (wedge_rank V W)
  rw [wedge_norm V W hVo] at hu
  have he : (hsNormSqSym (DQ V W) : ℂ) = innerK W ((2 : ℂ) • W - KV V W) -
      normSqK W + 2 * (star (wedge V W) ⬝ᵥ Qproj (wedge V W)) := by
    rw [hs_norm, dd, wedge_kernel, kv_form V W hW]
    linear_combination g_mixed V W hVo hW
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at hr
  linarith

end WDerivative
end

theorem solution (d : ℕ) (V W : KSp d) (hVo : IsHSOrthonormal V) (hW : innerK V W = 0) :
    (hsNormSqSym (DQ V W) : ℂ) =
        (1 / 2 : ℂ) * (3 * normSqK W + WernerTwoCopy.frobSq ((UV V)ᴴ * UV W) - innerK W (SOpAdj V (SOp V W)) -
          innerK (SOp V V) (SOp W W)) ∧
      hsNormSqSym (DQ V W) ≤ (innerK W ((2 : ℂ) • W - KV V W)).re ∧
      innerK W ((2 : ℂ) • W - KV V W) = 2 * normSqK W - innerK W (SOpAdj V (SOp V W)) := by
  exact ⟨WDerivative.formula V W hVo hW, WDerivative.bound V W hVo hW,
    WDerivative.kv_form V W hW⟩
