-- Prove2me | solution 1 for SFHeisGap.corollary_1_path
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:11:10.946044+00:00
-- url     : https://prove2.me/submissions/5efb0e2e-98cd-4118-9312-13777feafc3c

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian
import Theorems.hex_06.hex_05.Thm_SFHeisGap_theorem_1

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace W18C1
open SFHeisGap Filter Topology

/-- `⊗_k M_k`: the operator with entries `∏_k (M_k)_{x_k y_k}`. -/
def prodOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => ∏ k, M k (x k) (y k)

theorem prodOp_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp M * prodOp N = prodOp (fun k => M k * N k) := by
  ext x y
  simp only [prodOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem prodOp_one {n : ℕ} : prodOp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [prodOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext funext_iff.symm

theorem prodOp_conjTranspose {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp M)ᴴ = prodOp (fun k => (M k)ᴴ) := by
  ext x y
  simp only [prodOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]


theorem onQubit_eq_prodOp {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i U = prodOp (fun k => if k = i then U else 1) := by
  ext x y
  simp only [onQubit, prodOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_pos rfl]
  have hrest : ∏ k ∈ Finset.univ.erase i, (if k = i then U else 1) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i, (if x k = y k then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.ne_of_mem_erase hk), Matrix.one_apply]
  rw [hrest, Finset.prod_boole]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exfalso; apply h2; intro k hk; exact h1 k (Finset.ne_of_mem_erase hk)
  · exfalso; apply h1; intro k hk; exact h2 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  · rw [mul_zero]


theorem onQubit_conjTranspose {n : ℕ} (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit i P)ᴴ = onQubit i Pᴴ := by
  rw [onQubit_eq_prodOp, onQubit_eq_prodOp, prodOp_conjTranspose]
  congr 1
  funext k
  split_ifs <;> simp

theorem onQubit_comm {n : ℕ} (i j : Fin n) (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i P * onQubit j Q = onQubit j Q * onQubit i P := by
  rw [onQubit_eq_prodOp, onQubit_eq_prodOp, prodOp_mul, prodOp_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst hi; rw [if_pos rfl, if_neg hij]; simp
  · by_cases hj : k = j
    · subst hj; rw [if_neg hi, if_pos rfl]; simp
    · rw [if_neg hi, if_neg hj]

theorem herm_smul_real {n : ℕ} (r : ℝ) {A : QOp n} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_smul, hA]
  congr 1
  exact Complex.conj_ofReal r

theorem herm_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) : (onQubit i P * onQubit j Q).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_mul, onQubit_conjTranspose, onQubit_conjTranspose, hP, hQ,
    onQubit_comm i j hij]

theorem herm_site {n : ℕ} (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian) :
    (onQubit i P).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [onQubit_conjTranspose, hP]

theorem pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
theorem pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
theorem pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]


theorem herm_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QOp n)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f Matrix.IsHermitian (fun _ _ ha hb => ha.add hb)
    Matrix.isHermitian_zero hf


theorem ham_herm {n : ℕ} (D : HeisData n) : D.ham.IsHermitian := by
  unfold HeisData.ham
  apply Matrix.IsHermitian.sub
  · apply Matrix.IsHermitian.neg
    apply herm_sum
    intro p hp
    have hp' : p.1 < p.2 ∧ D.G.Adj p.1 p.2 := by
      classical
      simpa [HeisData.edges] using hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp'.1
    unfold HeisData.bondTerm
    refine ((((Matrix.IsHermitian.add ?_ ?_).add ?_).add ?_).add ?_) <;> apply herm_smul_real <;>
      apply herm_pair _ _ hne <;>
      first | exact pauliX_herm | exact pauliY_herm | exact pauliZ_herm
  · apply herm_sum
    intro i _
    refine (Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_) <;> apply herm_smul_real <;>
      apply herm_site <;>
      first | exact pauliX_herm | exact pauliY_herm | exact pauliZ_herm

/-! ## Sorted eigenvalues -/

theorem sort_rev (s : Multiset ℝ) : (s.sort (· ≤ ·)).reverse = s.sort (· ≥ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort s (· ≤ ·)
  · exact Multiset.pairwise_sort s (· ≥ ·)
  · apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq]

theorem map_re (s : Multiset ℂ) : s.map Complex.re = s.map (⇑RCLike.re) := by
  apply Multiset.map_congr rfl
  intro z _
  rfl

theorem eigLam_eq {n : ℕ} (M : QOp n) (hM : M.IsHermitian) (k : ℕ)
    (hk : k < Fintype.card (Fin n → Fin 2)) : eigLam M (k + 1) = hM.eigenvalues₀ ⟨k, hk⟩ := by
  unfold eigLam eigAsc
  rw [sort_rev, map_re, hM.sort_roots_charpoly_eq_eigenvalues₀, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

theorem eigE_eq {n : ℕ} (M : QOp n) (hM : M.IsHermitian) (k : ℕ)
    (hk : k < Fintype.card (Fin n → Fin 2)) :
    eigE M (k + 1) = hM.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - k, by omega⟩ := by
  unfold eigE
  have : eigAsc M = (List.ofFn hM.eigenvalues₀).reverse := by
    unfold eigAsc
    rw [← List.reverse_reverse ((Multiset.map Complex.re M.charpoly.roots).sort (· ≤ ·)), sort_rev,
      map_re, hM.sort_roots_charpoly_eq_eigenvalues₀]
  rw [this, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, List.length_ofFn]; exact hk),
    List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn]



/-! ## Rayleigh quotients -/

section ray

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rayleigh {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : EuclideanSpace ℂ ι) :
    RCLike.re ⟪w, toEuclideanLin M w⟫_ℂ =
      ∑ k, hM.eigenvalues₀ k *
        ‖⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ‖ ^ 2 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  rw [← ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace).sum_inner_mul_inner w (toEuclideanLin M w), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  set b := (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
  have h1 : ⟪b k, toEuclideanLin M w⟫_ℂ = (hM.eigenvalues₀ k : ℂ) * ⟪b k, w⟫_ℂ := by
    rw [← hT (b k) w, (isSymmetric_toEuclideanLin_iff.mpr hM).apply_eigenvectorBasis,
      inner_smul_left, RCLike.conj_ofReal]
    rfl
  rw [h1, ← inner_conj_symm w (b k)]
  set z := ⟪b k, w⟫_ℂ
  have : (starRingEnd ℂ) z * ((hM.eigenvalues₀ k : ℂ) * z) =
      ((hM.eigenvalues₀ k * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [this]
  rfl

theorem ray_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : EuclideanSpace ℂ ι) (c : ℝ)
    (h : ∀ k, ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ ≠ 0 →
      hM.eigenvalues₀ k ≤ c) :
    RCLike.re ⟪w, toEuclideanLin M w⟫_ℂ ≤ c * ‖w‖ ^ 2 := by
  rw [rayleigh hM, ← ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace).sum_sq_norm_inner_right w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_right (h k hk) (sq_nonneg _)

theorem ray_ge {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : EuclideanSpace ℂ ι) (c : ℝ)
    (h : ∀ k, ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ ≠ 0 →
      c ≤ hM.eigenvalues₀ k) :
    c * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, toEuclideanLin M w⟫_ℂ := by
  rw [rayleigh hM, ← ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace).sum_sq_norm_inner_right w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k, w⟫_ℂ = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_right (h k hk) (sq_nonneg _)

theorem ray_basis {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k : Fin (Fintype.card ι)) :
    RCLike.re ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace k,
      toEuclideanLin M ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
        finrank_euclideanSpace k)⟫_ℂ = hM.eigenvalues₀ k := by
  set hT := isSymmetric_toEuclideanLin_iff.mpr hM
  rw [hT.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k]
  simp [Matrix.IsHermitian.eigenvalues₀]

end ray

/-! ## Weyl's inequality for the ground energy -/

theorem re_inner_le_norm {n : ℕ} (C : QOp n) (w : EuclideanSpace ℂ (Fin n → Fin 2)) (hw : ‖w‖ = 1) :
    RCLike.re ⟪w, toEuclideanLin C w⟫_ℂ ≤ ‖C‖ := by
  calc RCLike.re ⟪w, toEuclideanLin C w⟫_ℂ ≤ |RCLike.re ⟪w, toEuclideanLin C w⟫_ℂ| := le_abs_self _
    _ ≤ ‖⟪w, toEuclideanLin C w⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖w‖ * ‖toEuclideanLin C w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖C‖ * ‖w‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Matrix.l2_opNorm_mulVec _ w
    _ = ‖C‖ := by rw [hw]; ring

theorem ground_le {n : ℕ} (A B : QOp n) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    eigE A 1 ≤ eigE B 1 + ‖A - B‖ := by
  have hN : 1 ≤ Fintype.card (Fin n → Fin 2) := Fintype.card_pos
  have eA : eigE A 1 = hA.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - 0, by omega⟩ :=
    eigE_eq A hA 0 (by omega)
  have eB : eigE B 1 = hB.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - 0, by omega⟩ :=
    eigE_eq B hB 0 (by omega)
  set j : Fin (Fintype.card (Fin n → Fin 2)) := ⟨Fintype.card (Fin n → Fin 2) - 1 - 0, by omega⟩
  set bB := (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvectorBasis finrank_euclideanSpace
  have hw : ‖bB j‖ = 1 := bB.orthonormal.1 j
  have h1 := ray_ge hA (bB j) (hA.eigenvalues₀ j) (fun k _ => hA.eigenvalues₀_antitone (by
    show k.val ≤ Fintype.card (Fin n → Fin 2) - 1 - 0
    have := k.isLt; omega))
  rw [hw, one_pow, mul_one] at h1
  have h2 := ray_basis hB j
  have h3 := re_inner_le_norm (A - B) (bB j) hw
  have e : RCLike.re ⟪bB j, toEuclideanLin (A - B) (bB j)⟫_ℂ =
      RCLike.re ⟪bB j, toEuclideanLin A (bB j)⟫_ℂ - RCLike.re ⟪bB j, toEuclideanLin B (bB j)⟫_ℂ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
  rw [eA, eB]
  linarith

theorem weyl_ground {n : ℕ} (A B : QOp n) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |eigE A 1 - eigE B 1| ≤ ‖A - B‖ := by
  have h1 := ground_le A B hA hB
  have h2 := ground_le B A hB hA
  rw [norm_sub_rev] at h2
  rw [abs_le]; constructor <;> linarith

/-! ## The total `Z` field -/

def zs {n : ℕ} (x : Fin n → Fin 2) : ℝ := ∑ i : Fin n, (1 - 2 * ((x i).val : ℝ))

theorem pauliZ_apply (a b : Fin 2) :
    pauliZ a b = if a = b then ((1 - 2 * (a.val : ℝ) : ℝ) : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliZ] <;> norm_num

theorem sumZ_eq (n : ℕ) : sumZ n = diagonal (fun x => ((zs x : ℝ) : ℂ)) := by
  ext x y
  unfold sumZ
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, zs]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    unfold onQubit
    rw [Matrix.of_apply, if_pos (fun _ _ => rfl), pauliZ_apply, if_pos rfl]
    push_cast
    ring
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro i _
    unfold onQubit
    rw [Matrix.of_apply]
    split_ifs with h
    · rw [pauliZ_apply, if_neg]
      intro hi
      apply hxy
      funext k
      by_cases hk : k = i
      · rw [hk]; exact hi
      · exact h k hk
    · rfl


theorem zs_le {n : ℕ} (x : Fin n → Fin 2) : zs x ≤ n := by
  unfold zs
  calc ∑ i : Fin n, (1 - 2 * ((x i).val : ℝ)) ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _; have : (0 : ℝ) ≤ (x i).val := Nat.cast_nonneg _; linarith
    _ = n := by simp

theorem neg_le_zs {n : ℕ} (x : Fin n → Fin 2) : -(n : ℝ) ≤ zs x := by
  unfold zs
  calc -(n : ℝ) = ∑ _i : Fin n, (-1 : ℝ) := by simp
    _ ≤ ∑ i : Fin n, (1 - 2 * ((x i).val : ℝ)) := by
        apply Finset.sum_le_sum; intro i _
        have : ((x i).val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (x i).isLt
        linarith

theorem zs_zero {n : ℕ} : zs (0 : Fin n → Fin 2) = n := by
  unfold zs; simp

theorem norm_sumZ {n : ℕ} : ‖sumZ n‖ = n := by
  rw [sumZ_eq, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨neg_le_zs x, zs_le x⟩
  · have := norm_le_pi_norm (fun x : Fin n → Fin 2 => ((zs x : ℝ) : ℂ)) 0
    rw [zs_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at this
    exact this

/-! ## Ground energy of a real diagonal operator -/

theorem sorted_head {s : Multiset ℝ} (hs : s ≠ 0) :
    (s.sort (· ≤ ·)).getD 0 0 ∈ s ∧ ∀ y ∈ s, (s.sort (· ≤ ·)).getD 0 0 ≤ y := by
  have hsort := Multiset.pairwise_sort s (· ≤ ·)
  have hmem : ∀ y, y ∈ s.sort (· ≤ ·) ↔ y ∈ s := fun y => Multiset.mem_sort _
  cases h : s.sort (· ≤ ·) with
  | nil =>
    exfalso; apply hs
    have := congrArg (fun l : List ℝ => (l : Multiset ℝ)) h
    simpa [Multiset.sort_eq] using this
  | cons a t =>
    rw [h] at hsort hmem
    simp only [List.getD_cons_zero]
    refine ⟨(hmem a).1 (List.mem_cons_self), fun y hy => ?_⟩
    rcases List.mem_cons.1 ((hmem y).2 hy) with h1 | h1
    · rw [h1]
    · exact (List.pairwise_cons.1 hsort).1 y h1

theorem eigE_diag {n : ℕ} (r : (Fin n → Fin 2) → ℝ) (x0 : Fin n → Fin 2) (hmin : ∀ x, r x0 ≤ r x) :
    eigE (Matrix.diagonal (fun x => ((r x : ℝ) : ℂ))) 1 = r x0 := by
  unfold eigE eigAsc
  have hprod : (∏ i, (Polynomial.X - Polynomial.C ((r i : ℝ) : ℂ))) =
      ((Finset.univ.val.map (fun i => ((r i : ℝ) : ℂ))).map
        (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map]; rfl
  rw [Matrix.charpoly_diagonal, hprod, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Nat.sub_self, Multiset.map_map, Function.comp_def, Complex.ofReal_re]
  have hs : (Finset.univ.val.map fun x => r x) ≠ 0 := by
    intro h
    have := congrArg Multiset.card h
    simp at this
  obtain ⟨h1, h2⟩ := sorted_head hs
  apply le_antisymm
  · exact h2 (r x0) (Multiset.mem_map.2 ⟨x0, Finset.mem_univ_val _, rfl⟩)
  · obtain ⟨x, _, hx⟩ := Multiset.mem_map.1 h1
    rw [← hx]; exact hmin x

end W18C1

open SFHeisGap W18C1 in
/-- **Adiabatic path in the proof of Corollary 1** (arXiv:2607.14401v1, p. 2-3). -/
theorem solution {n : ℕ} (hn : 1 ≤ n) (D : HeisData n) (hD : D.IsSF) (ε : ℝ)
    (hε : 0 < ε) :
    let δ : ℝ := ε / (2 * n)
    let Hs : ℝ → QOp n := fun s => (s : ℂ) • D.ham - ((1 + δ - s : ℝ) : ℂ) • sumZ n
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∃ D' : HeisData n, D'.IsSF ∧ D'.ham = Hs s ∧ ∀ i, 1 + δ - s ≤ D'.μz i) ∧
        δ ≤ 1 + δ - s ∧ 2 * δ ≤ eigE (Hs s) 2 - eigE (Hs s) 1) ∧
      (Hs 0) *ᵥ ket0 n = (eigE (Hs 0) 1 : ℂ) • ket0 n ∧
      |eigE D.ham 1 - eigE (Hs 1) 1| ≤ opNorm (D.ham - Hs 1) ∧
      opNorm (D.ham - Hs 1) = δ * n ∧ δ * n ≤ ε / 2 := by
  intro δ Hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < δ := by positivity
  let Ds : ℝ → HeisData n := fun s =>
    { G := D.G, Jz := fun i j => s * D.Jz i j, Jxx := fun i j => s * D.Jxx i j,
      Jyy := fun i j => s * D.Jyy i j, Jxy := fun i j => s * D.Jxy i j,
      Jyx := fun i j => s * D.Jyx i j, μx := fun i => s * D.μx i, μy := fun i => s * D.μy i,
      μz := fun i => s * D.μz i + (1 + δ - s) }
  have hedges : ∀ s, (Ds s).edges = D.edges := fun s => rfl
  have hbt : ∀ s i j, (Ds s).bondTerm i j = (s : ℂ) • D.bondTerm i j := by
    intro s i j
    simp only [HeisData.bondTerm, Ds]
    push_cast
    simp only [smul_add, smul_smul]
  have hf : ∀ s i, (((Ds s).μx i : ℂ) • onQubit i pauliX + ((Ds s).μy i : ℂ) • onQubit i pauliY +
      ((Ds s).μz i : ℂ) • onQubit i pauliZ) =
      (s : ℂ) • ((D.μx i : ℂ) • onQubit i pauliX + (D.μy i : ℂ) • onQubit i pauliY +
        (D.μz i : ℂ) • onQubit i pauliZ) + ((1 + δ - s : ℝ) : ℂ) • onQubit i pauliZ := by
    intro s i
    simp only [Ds]
    push_cast
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hham : ∀ s, (Ds s).ham = Hs s := by
    intro s
    show (Ds s).ham = (s : ℂ) • D.ham - ((1 + δ - s : ℝ) : ℂ) • sumZ n
    unfold HeisData.ham sumZ
    rw [hedges]
    simp only [hbt, hf]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    simp only [smul_sub, smul_neg]
    abel
  have hSF : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Ds s).IsSF := by
    intro s hs
    refine ⟨fun p hp => ?_, fun i => ?_⟩
    · have hc : (Ds s).couplingMat p.1 p.2 = s • D.couplingMat p.1 p.2 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [HeisData.couplingMat, Ds]
      rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left (hD.1 p hp) hs.1
    · show 0 ≤ s * D.μz i + (1 + δ - s)
      have := mul_nonneg hs.1 (hD.2 i)
      linarith [hs.2]
  have hμ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, 1 + δ - s ≤ (Ds s).μz i := by
    intro s hs i
    show 1 + δ - s ≤ s * D.μz i + (1 + δ - s)
    have := mul_nonneg hs.1 (hD.2 i)
    linarith
  have hHerm : ∀ s, (Hs s).IsHermitian := fun s => by rw [← hham s]; exact ham_herm _
  refine ⟨fun s hs => ⟨⟨Ds s, hSF s hs, hham s, hμ s hs⟩, by linarith [hs.2], ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := (SFHeisGap.theorem_1 hn (Ds s) (hSF s hs)).1
    rw [hham s] at h1
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h2 : 1 + δ - s ≤ ⨅ i : Fin n, (Ds s).μz i := le_ciInf (hμ s hs)
    linarith [hs.2]
  · -- the initial Hamiltonian is diagonal with ground state `|0^n⟩`
    have h0 : Hs 0 = Matrix.diagonal (fun x => (((-(1 + δ)) * zs x : ℝ) : ℂ)) := by
      show ((0 : ℝ) : ℂ) • D.ham - ((1 + δ - 0 : ℝ) : ℂ) • sumZ n = _
      rw [sumZ_eq, ← Matrix.diagonal_smul]
      ext x y
      simp only [Complex.ofReal_zero, zero_smul, zero_sub, Matrix.neg_apply, Matrix.diagonal_apply,
        Pi.smul_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have hE : eigE (Hs 0) 1 = -(1 + δ) * n := by
      rw [h0, eigE_diag _ 0 (fun x => by
        have := zs_le x
        rw [zs_zero]
        nlinarith)]
      rw [zs_zero]
    rw [hE, h0]
    ext x
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    unfold ket0
    split_ifs with hx
    · subst hx; rw [zs_zero]
    · simp
  · have := weyl_ground D.ham (Hs 1) (ham_herm D) (hHerm 1)
    exact this
  · show ‖D.ham - Hs 1‖ = δ * n
    have e : D.ham - Hs 1 = (δ : ℂ) • sumZ n := by
      show D.ham - (((1 : ℝ) : ℂ) • D.ham - ((1 + δ - 1 : ℝ) : ℂ) • sumZ n) = _
      rw [Complex.ofReal_one, one_smul, sub_sub_cancel]
      congr 2
      ring
    rw [e, norm_smul, norm_sumZ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  · show ε / (2 * n) * n ≤ ε / 2
    rw [le_iff_eq_or_lt]; left
    field_simp
