-- Prove2me | solution 1 for AHU.Matrix.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T00:43:23.650215+00:00
-- url     : https://prove2.me/submissions/f6f0aaa8-d315-468b-90d8-31697bf42f46

import Mathlib
import Definitions.hex_fd.hex_35.Def_AHU_Matrix_IsUpperTriangular
import Definitions.hex_f3.hex_ed.Def_AHU_Matrix_IsPermutationMatrix
import Definitions.hex_b1.hex_b6.Def_AHU_Matrix_Factor
import Theorems.hex_c2.hex_3f.Thm_AHU_Matrix_lemma_6_3

set_option autoImplicit false

open AHU.Matrix

namespace Theorem63Proof

variable {K : Type*} [Field K]

/-! ### Basic entrywise helpers for block operations -/

omit [Field K] in
lemma eq_of_topRows_bottomRows {h p : ℕ} {X Y : _root_.Matrix (Fin (h + h)) (Fin p) K}
    (ht : topRows X = topRows Y) (hb : bottomRows X = bottomRows Y) : X = Y := by
  ext i j
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · exact congrFun (congrFun ht i1) j
  · exact congrFun (congrFun hb i2) j

omit [Field K] in
lemma eq_of_firstCols_lastCols {r h q : ℕ} {X Y : _root_.Matrix (Fin r) (Fin (h + q)) K}
    (hf : firstCols X = firstCols Y) (hl : lastCols X = lastCols Y) : X = Y := by
  ext i j
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · exact congrFun (congrFun hf i) j1
  · exact congrFun (congrFun hl i) j2

@[simp] lemma firstCols_sub {r h q : ℕ} (X Y : _root_.Matrix (Fin r) (Fin (h + q)) K) :
    firstCols (X - Y) = firstCols X - firstCols Y := rfl

@[simp] lemma firstCols_mul {r s h q : ℕ} (X : _root_.Matrix (Fin r) (Fin s) K)
    (Y : _root_.Matrix (Fin s) (Fin (h + q)) K) :
    firstCols (X * Y) = X * firstCols Y := by
  ext i j
  simp [firstCols, Matrix.mul_apply]

@[simp] lemma topRows_mul {h s p : ℕ} (X : _root_.Matrix (Fin (h + h)) (Fin s) K)
    (Y : _root_.Matrix (Fin s) (Fin p) K) :
    topRows (X * Y) = topRows X * Y := by
  ext i j
  simp [topRows, Matrix.mul_apply]

@[simp] lemma bottomRows_mul {h s p : ℕ} (X : _root_.Matrix (Fin (h + h)) (Fin s) K)
    (Y : _root_.Matrix (Fin s) (Fin p) K) :
    bottomRows (X * Y) = bottomRows X * Y := by
  ext i j
  simp [bottomRows, Matrix.mul_apply]

lemma finSumFinEquiv_symm_castAdd' {h q : ℕ} (i : Fin h) :
    (finSumFinEquiv (m := h) (n := q)).symm (Fin.castAdd q i) = Sum.inl i :=
  (Equiv.symm_apply_eq _).mpr (by simp)

lemma finSumFinEquiv_symm_natAdd' {h q : ℕ} (j : Fin q) :
    (finSumFinEquiv (m := h) (n := q)).symm (Fin.natAdd h j) = Sum.inr j :=
  (Equiv.symm_apply_eq _).mpr (by simp)

lemma embedPerm_castAdd_castAdd {h q : ℕ} (P2 : _root_.Matrix (Fin q) (Fin q) K)
    (i j : Fin h) :
    embedPerm (h := h) P2 (Fin.castAdd q i) (Fin.castAdd q j) = (1 : _root_.Matrix (Fin h) (Fin h) K) i j := by
  unfold embedPerm
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_castAdd',
    finSumFinEquiv_symm_castAdd']
  rfl

lemma embedPerm_castAdd_natAdd {h q : ℕ} (P2 : _root_.Matrix (Fin q) (Fin q) K)
    (i : Fin h) (j : Fin q) :
    embedPerm (h := h) P2 (Fin.castAdd q i) (Fin.natAdd h j) = 0 := by
  unfold embedPerm
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_castAdd',
    finSumFinEquiv_symm_natAdd']
  rfl

lemma embedPerm_natAdd_castAdd {h q : ℕ} (P2 : _root_.Matrix (Fin q) (Fin q) K)
    (i : Fin q) (j : Fin h) :
    embedPerm (h := h) P2 (Fin.natAdd h i) (Fin.castAdd q j) = 0 := by
  unfold embedPerm
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_natAdd',
    finSumFinEquiv_symm_castAdd']
  rfl

lemma embedPerm_natAdd_natAdd {h q : ℕ} (P2 : _root_.Matrix (Fin q) (Fin q) K)
    (i j : Fin q) :
    embedPerm (h := h) P2 (Fin.natAdd h i) (Fin.natAdd h j) = P2 i j := by
  unfold embedPerm
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_natAdd',
    finSumFinEquiv_symm_natAdd']
  rfl

lemma assembleL_castAdd_castAdd {h : ℕ} (L1 M L2 : _root_.Matrix (Fin h) (Fin h) K)
    (i j : Fin h) :
    assembleL L1 M L2 (Fin.castAdd h i) (Fin.castAdd h j) = L1 i j := by
  unfold assembleL
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_castAdd',
    finSumFinEquiv_symm_castAdd']
  rfl

lemma assembleL_castAdd_natAdd {h : ℕ} (L1 M L2 : _root_.Matrix (Fin h) (Fin h) K)
    (i j : Fin h) :
    assembleL L1 M L2 (Fin.castAdd h i) (Fin.natAdd h j) = 0 := by
  unfold assembleL
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_castAdd',
    finSumFinEquiv_symm_natAdd']
  rfl

lemma assembleL_natAdd_castAdd {h : ℕ} (L1 M L2 : _root_.Matrix (Fin h) (Fin h) K)
    (i j : Fin h) :
    assembleL L1 M L2 (Fin.natAdd h i) (Fin.castAdd h j) = M i j := by
  unfold assembleL
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_natAdd',
    finSumFinEquiv_symm_castAdd']
  rfl

lemma assembleL_natAdd_natAdd {h : ℕ} (L1 M L2 : _root_.Matrix (Fin h) (Fin h) K)
    (i j : Fin h) :
    assembleL L1 M L2 (Fin.natAdd h i) (Fin.natAdd h j) = L2 i j := by
  unfold assembleL
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_natAdd',
    finSumFinEquiv_symm_natAdd']
  rfl

lemma assembleU_castAdd {h q : ℕ} (H : _root_.Matrix (Fin h) (Fin (h + q)) K)
    (U2 : _root_.Matrix (Fin h) (Fin q) K) (i : Fin h) (j : Fin (h + q)) :
    assembleU H U2 (Fin.castAdd h i) j = H i j := by
  unfold assembleU
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_castAdd']
  rfl

lemma assembleU_natAdd_castAdd {h q : ℕ} (H : _root_.Matrix (Fin h) (Fin (h + q)) K)
    (U2 : _root_.Matrix (Fin h) (Fin q) K) (i j : Fin h) :
    assembleU H U2 (Fin.natAdd h i) (Fin.castAdd q j) = 0 := by
  unfold assembleU
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_natAdd']
  change (_root_.Matrix.reindex (Equiv.refl _) finSumFinEquiv
    (_root_.Matrix.fromCols (0 : _root_.Matrix (Fin h) (Fin h) K) U2)) i (Fin.castAdd q j) = 0
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_castAdd']
  rfl

lemma assembleU_natAdd_natAdd {h q : ℕ} (H : _root_.Matrix (Fin h) (Fin (h + q)) K)
    (U2 : _root_.Matrix (Fin h) (Fin q) K) (i : Fin h) (j : Fin q) :
    assembleU H U2 (Fin.natAdd h i) (Fin.natAdd h j) = U2 i j := by
  unfold assembleU
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_natAdd']
  change (_root_.Matrix.reindex (Equiv.refl _) finSumFinEquiv
    (_root_.Matrix.fromCols (0 : _root_.Matrix (Fin h) (Fin h) K) U2)) i (Fin.natAdd h j) = U2 i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_natAdd']
  rfl

/-! ### Permutation matrix properties -/

lemma isPermutationMatrix_iff_exists_equiv {n : ℕ} (P : _root_.Matrix (Fin n) (Fin n) K) :
    IsPermutationMatrix P ↔ ∃ e : Equiv.Perm (Fin n), ∀ i j, P i j = if j = e i then 1 else 0 := by
  constructor
  · rintro ⟨h01, hrow, hcol⟩
    choose f hf1 hfunq using hrow
    choose g hg1 hgunq using hcol
    have hfg : Function.LeftInverse g f := fun i => (hgunq (f i) i (hf1 i)).symm
    have hgf : Function.RightInverse g f := fun j => (hfunq (g j) j (hg1 j)).symm
    refine ⟨⟨f, g, hfg, hgf⟩, fun i j => ?_⟩
    by_cases h : j = f i
    · subst h
      change P i (f i) = if f i = f i then 1 else 0
      simp only [↓reduceIte]
      exact hf1 i
    · change P i j = if j = f i then 1 else 0
      simp only [h, ↓reduceIte]
      rcases h01 i j with h0 | h1
      · exact h0
      · exact absurd (hfunq i j h1) h
  · rintro ⟨e, he⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      rw [he i j]
      split_ifs <;> simp
    · intro i
      refine ⟨e i, ?_, ?_⟩
      · simp [he]
      · intro j hj
        rw [he i j] at hj
        split_ifs at hj with h
        · exact h
        · exact absurd hj zero_ne_one
    · intro j
      refine ⟨e.symm j, ?_, ?_⟩
      · simp [he]
      · intro i hi
        rw [he i j] at hi
        split_ifs at hi with h
        · exact e.eq_symm_apply.mpr h.symm
        · exact absurd hi zero_ne_one

lemma permMatrix_isPermutationMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsPermutationMatrix (σ.permMatrix K) := by
  rw [isPermutationMatrix_iff_exists_equiv]
  refine ⟨σ, fun i j => ?_⟩
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

lemma isPermutationMatrix_mul_transpose {n : ℕ} {P : _root_.Matrix (Fin n) (Fin n) K}
    (hP : IsPermutationMatrix P) : P * P.transpose = 1 := by
  rw [isPermutationMatrix_iff_exists_equiv] at hP
  rcases hP with ⟨e, he⟩
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, he]
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isPermutationMatrix_isUnit_det {n : ℕ} {P : _root_.Matrix (Fin n) (Fin n) K}
    (hP : IsPermutationMatrix P) : IsUnit P.det := by
  have h1 := congrArg Matrix.det (isPermutationMatrix_mul_transpose hP)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1

lemma isPermutationMatrix_inv_mul {n : ℕ} {P : _root_.Matrix (Fin n) (Fin n) K}
    (hP : IsPermutationMatrix P) : P⁻¹ * P = 1 :=
  Matrix.nonsing_inv_mul P (isPermutationMatrix_isUnit_det hP)

lemma isPermutationMatrix_mul_inv {n : ℕ} {P : _root_.Matrix (Fin n) (Fin n) K}
    (hP : IsPermutationMatrix P) : P * P⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P (isPermutationMatrix_isUnit_det hP)

lemma isPermutationMatrix_mul {n : ℕ} {P Q : _root_.Matrix (Fin n) (Fin n) K}
    (hP : IsPermutationMatrix P) (hQ : IsPermutationMatrix Q) :
    IsPermutationMatrix (P * Q) := by
  rw [isPermutationMatrix_iff_exists_equiv] at hP hQ ⊢
  rcases hP with ⟨e1, he1⟩
  rcases hQ with ⟨e2, he2⟩
  refine ⟨e1.trans e2, fun i k => ?_⟩
  simp only [Matrix.mul_apply, he1, he2, Equiv.trans_apply]
  rw [Finset.sum_eq_single (e1 i)]
  · simp only [↓reduceIte, one_mul]; rfl
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isPermutationMatrix_embedPerm {h q : ℕ} {P2 : _root_.Matrix (Fin q) (Fin q) K}
    (hP2 : IsPermutationMatrix P2) :
    IsPermutationMatrix (embedPerm (h := h) P2) := by
  rw [isPermutationMatrix_iff_exists_equiv] at hP2 ⊢
  rcases hP2 with ⟨e2, he2⟩
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin h)) e2).trans finSumFinEquiv),
    fun i j => ?_⟩
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i <;>
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · simp [embedPerm_castAdd_castAdd, Matrix.one_apply, eq_comm, Fin.ext_iff]
  · simp [embedPerm_castAdd_natAdd, Fin.ext_iff]; omega
  · simp [embedPerm_natAdd_castAdd, Fin.ext_iff]; omega
  · simp [embedPerm_natAdd_natAdd, he2, Fin.ext_iff]

lemma embedPerm_mul {h q : ℕ} (P Q : _root_.Matrix (Fin q) (Fin q) K) :
    embedPerm (h := h) P * embedPerm (h := h) Q = embedPerm (h := h) (P * Q) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_add]
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
    · simp [embedPerm_castAdd_castAdd, embedPerm_castAdd_natAdd, Matrix.one_apply]
    · simp [embedPerm_castAdd_castAdd, embedPerm_castAdd_natAdd, embedPerm_natAdd_natAdd]
  · refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
    · simp [embedPerm_natAdd_castAdd, embedPerm_castAdd_castAdd, embedPerm_natAdd_natAdd]
    · simp [embedPerm_natAdd_castAdd, embedPerm_castAdd_natAdd, embedPerm_natAdd_natAdd,
        Matrix.mul_apply]

lemma embedPerm_one {h q : ℕ} :
    embedPerm (h := h) (1 : _root_.Matrix (Fin q) (Fin q) K) = 1 := by
  ext i j
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i <;>
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · simp [embedPerm_castAdd_castAdd, Matrix.one_apply, Fin.ext_iff]
  · simp [embedPerm_castAdd_natAdd, Matrix.one_apply, Fin.ext_iff]; omega
  · simp [embedPerm_natAdd_castAdd, Matrix.one_apply, Fin.ext_iff]; omega
  · simp [embedPerm_natAdd_natAdd, Matrix.one_apply, Fin.ext_iff]

lemma embedPerm_inv {h q : ℕ} {P2 : _root_.Matrix (Fin q) (Fin q) K}
    (hP2 : IsPermutationMatrix P2) :
    (embedPerm (h := h) P2)⁻¹ = embedPerm (h := h) P2⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [embedPerm_mul, isPermutationMatrix_mul_inv hP2, embedPerm_one]

lemma mul_embedPerm_castAdd {r h q : ℕ} (X : _root_.Matrix (Fin r) (Fin (h + q)) K)
    (P2 : _root_.Matrix (Fin q) (Fin q) K) (i : Fin r) (j : Fin h) :
    (X * embedPerm (h := h) P2) i (Fin.castAdd q j) = X i (Fin.castAdd q j) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_add, embedPerm_castAdd_castAdd,
    embedPerm_natAdd_castAdd, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapCols_mul_self {p : ℕ} (c : Fin p) :
    swapCols (K := K) c * swapCols (K := K) c = 1 := by
  unfold swapCols
  rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]

lemma mul_swapCols_zero {p : ℕ} (A : _root_.Matrix (Fin 1) (Fin p) K) (c : Fin p) :
    (A * swapCols (K := K) c) (0 : Fin 1) ⟨0, c.pos⟩ = A 0 c := by
  have h : (A * swapCols (K := K) c) (0 : Fin 1) ⟨0, c.pos⟩ =
      Matrix.vecMul (A 0) (swapCols (K := K) c) ⟨0, c.pos⟩ := rfl
  rw [h, swapCols, Matrix.vecMul_permMatrix]
  simp [Equiv.swap_apply_left]

/-! ### Triangularity preservation -/

lemma isUnitLowerTriangular_one {m : ℕ} :
    IsUnitLowerTriangular (1 : _root_.Matrix (Fin m) (Fin m) K) := by
  refine ⟨fun i j hij => ?_, fun i => by simp⟩
  have hne : i ≠ j := fun h => by subst h; omega
  simp [hne]

lemma isUnitLowerTriangular_assembleL {h : ℕ} {L1 M L2 : _root_.Matrix (Fin h) (Fin h) K}
    (h1 : IsUnitLowerTriangular L1) (h2 : IsUnitLowerTriangular L2) :
    IsUnitLowerTriangular (assembleL L1 M L2) := by
  constructor
  · intro i j hij
    revert hij
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i <;>
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
    · intro hij
      rw [assembleL_castAdd_castAdd]
      exact h1.1 i1 j1 (by simpa using hij)
    · intro _
      rw [assembleL_castAdd_natAdd]
    · intro hij
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
      omega
    · intro hij
      rw [assembleL_natAdd_natAdd]
      exact h2.1 i2 j2 (by simp only [Fin.val_natAdd] at hij; omega)
  · intro i
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · rw [assembleL_castAdd_castAdd]; exact h1.2 i1
    · rw [assembleL_natAdd_natAdd]; exact h2.2 i2

lemma isUpperTriangular_assembleU {h q : ℕ}
    {U1 : _root_.Matrix (Fin h) (Fin (h + q)) K}
    {U2 : _root_.Matrix (Fin h) (Fin q) K}
    {P2 : _root_.Matrix (Fin q) (Fin q) K}
    (hU1 : IsUpperTriangular U1) (hU2 : IsUpperTriangular U2)
    (hP2 : IsPermutationMatrix P2) :
    IsUpperTriangular (assembleU (U1 * (embedPerm (h := h) P2)⁻¹) U2) := by
  intro i j hij
  revert hij
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i <;>
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · intro hij
    rw [assembleU_castAdd, embedPerm_inv hP2, mul_embedPerm_castAdd]
    exact hU1 i1 (Fin.castAdd q j1) (by simpa using hij)
  · intro hij
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hij
    omega
  · intro _
    rw [assembleU_natAdd_castAdd]
  · intro hij
    rw [assembleU_natAdd_natAdd]
    exact hU2 i2 j2 (by simp only [Fin.val_natAdd] at hij; omega)

/-! ### Block factorization identity for `Factor.step` -/

lemma assembleU_mul_embedPerm {h q : ℕ}
    (U1 : _root_.Matrix (Fin h) (Fin (h + q)) K)
    (U2 : _root_.Matrix (Fin h) (Fin q) K)
    (P2 : _root_.Matrix (Fin q) (Fin q) K)
    (hP2 : IsPermutationMatrix P2) :
    topRows (assembleU (U1 * (embedPerm (h := h) P2)⁻¹) U2 * embedPerm (h := h) P2) = U1 ∧
    firstCols (bottomRows (assembleU (U1 * (embedPerm (h := h) P2)⁻¹) U2 * embedPerm (h := h) P2)) = 0 ∧
    lastCols (bottomRows (assembleU (U1 * (embedPerm (h := h) P2)⁻¹) U2 * embedPerm (h := h) P2)) = U2 * P2 := by
  have hP3 := isPermutationMatrix_embedPerm (h := h) hP2
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have htop : topRows (assembleU (U1 * (embedPerm (h := h) P2)⁻¹) U2) =
        U1 * (embedPerm (h := h) P2)⁻¹ := by
      ext i1 j1; exact assembleU_castAdd _ _ i1 j1
    rw [topRows_mul, htop, Matrix.mul_assoc, isPermutationMatrix_inv_mul hP3, Matrix.mul_one]
  · ext i j
    simp only [firstCols, bottomRows, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      Fin.sum_univ_add, assembleU_natAdd_castAdd, embedPerm_natAdd_castAdd, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.zero_apply]
  · ext i j
    simp only [lastCols, bottomRows, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      Fin.sum_univ_add, assembleU_natAdd_castAdd, assembleU_natAdd_natAdd,
      embedPerm_natAdd_natAdd, zero_mul, Finset.sum_const_zero, zero_add]

lemma assembleL_mul_blocks {h p : ℕ} (L1 M L2 : _root_.Matrix (Fin h) (Fin h) K)
    (X : _root_.Matrix (Fin (h + h)) (Fin p) K) :
    topRows (assembleL L1 M L2 * X) = L1 * topRows X ∧
    bottomRows (assembleL L1 M L2 * X) = M * topRows X + L2 * bottomRows X := by
  constructor
  · ext i j
    simp only [topRows, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fin.sum_univ_add,
      assembleL_castAdd_castAdd, assembleL_castAdd_natAdd, zero_mul, Finset.sum_const_zero,
      add_zero]
  · ext i j
    simp only [bottomRows, topRows, Matrix.submatrix_apply, id_eq, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_add, assembleL_natAdd_castAdd, assembleL_natAdd_natAdd]

/-! ### Unconditional soundness of `Factor` -/

lemma factor_sound {m p : ℕ} {A : _root_.Matrix (Fin m) (Fin p) K}
    {L : _root_.Matrix (Fin m) (Fin m) K}
    {U : _root_.Matrix (Fin m) (Fin p) K}
    {P : _root_.Matrix (Fin p) (Fin p) K}
    (hF : Factor A L U P) :
    IsUnitLowerTriangular L ∧ IsUpperTriangular U ∧ IsPermutationMatrix P ∧
      A = L * U * P ∧ ∀ (i : Fin m) (hi : i.val < p), U i ⟨i.val, hi⟩ ≠ 0 := by
  induction hF with
  | base A c hc =>
    refine ⟨isUnitLowerTriangular_one, ?_, permMatrix_isPermutationMatrix _, ?_, ?_⟩
    · intro i j hij
      have hi : i.val = 0 := by omega
      omega
    · change A = ((1 : _root_.Matrix (Fin 1) (Fin 1) K) * (A * swapCols (K := K) c)) *
          swapCols (K := K) c
      rw [Matrix.one_mul, Matrix.mul_assoc, swapCols_mul_self, Matrix.mul_one]
    · intro i hi
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      have hfin : (⟨(0 : Fin 1).val, hi⟩ : Fin _) = ⟨0, c.pos⟩ := Fin.ext rfl
      rw [hfin]
      change (A * swapCols (K := K) c) (0 : Fin 1) ⟨0, c.pos⟩ ≠ 0
      rw [mul_swapCols_zero]
      exact hc
  | @step h q A L1 U1 P1 L2 U2 P2 h6 h9 h11 ih6 ih11 =>
    rcases ih6 with ⟨hL1, hU1, hP1, hEq1, hDiag1⟩
    rcases ih11 with ⟨hL2, hU2, hP2, hEq2, hDiag2⟩
    have hP3 := isPermutationMatrix_embedPerm (h := h) hP2
    refine ⟨isUnitLowerTriangular_assembleL hL1 hL2,
      isUpperTriangular_assembleU hU1 hU2 hP2,
      isPermutationMatrix_mul hP3 hP1, ?_, ?_⟩
    · -- A = L * U * P
      set D := bottomRows A * P1⁻¹
      set E := firstCols U1
      set F := firstCols D
      set G := D - F * E⁻¹ * U1
      set P3 := embedPerm (h := h) P2
      set L := assembleL L1 (F * E⁻¹) L2
      set U := assembleU (U1 * P3⁻¹) U2
      have hUP3 := assembleU_mul_embedPerm U1 U2 P2 hP2
      have hLUP3 := assembleL_mul_blocks L1 (F * E⁻¹) L2 (U * P3)
      have hG_first : firstCols G = 0 := by
        simp only [G, firstCols_sub, firstCols_mul, Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul E h9, Matrix.mul_one]
        exact sub_self F
      have hL2U2P2 : L2 * bottomRows (U * P3) = G := by
        apply eq_of_firstCols_lastCols
        · rw [firstCols_mul, hUP3.2.1, Matrix.mul_zero, hG_first]
        · have hlast : lastCols (L2 * bottomRows (U * P3)) = L2 * lastCols (bottomRows (U * P3)) := by
            ext i j; simp [lastCols, Matrix.mul_apply]
          rw [hlast, hUP3.2.2, ← Matrix.mul_assoc, ← hEq2]
      symm
      apply eq_of_topRows_bottomRows
      · rw [show L * U * (P3 * P1) = (L * (U * P3)) * P1 by simp [Matrix.mul_assoc]]
        rw [topRows_mul, hLUP3.1, hUP3.1, ← hEq1]
      · rw [show L * U * (P3 * P1) = (L * (U * P3)) * P1 by simp [Matrix.mul_assoc]]
        rw [bottomRows_mul, hLUP3.2, hUP3.1, hL2U2P2]
        have hsum : F * E⁻¹ * U1 + G = D := by
          simp only [G, add_sub_cancel]
        rw [hsum, show D * P1 = bottomRows A * (P1⁻¹ * P1) by simp [D, Matrix.mul_assoc],
          isPermutationMatrix_inv_mul hP1, Matrix.mul_one]
    · -- All diagonal entries of U are nonzero
      intro i hi
      revert hi
      refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
      · intro hi
        have hcol : (⟨(Fin.castAdd h i1).val, hi⟩ : Fin (h + q)) = Fin.castAdd q i1 :=
          Fin.ext rfl
        rw [hcol, assembleU_castAdd, embedPerm_inv hP2, mul_embedPerm_castAdd]
        exact hDiag1 i1 (Nat.lt_of_lt_of_le i1.isLt (Nat.le_add_right h q))
      · intro hi
        have hi2q : i2.val < q := by simp only [Fin.val_natAdd] at hi; omega
        have hcol : (⟨(Fin.natAdd h i2).val, hi⟩ : Fin (h + q)) = Fin.natAdd h ⟨i2.val, hi2q⟩ :=
          Fin.ext rfl
        rw [hcol, assembleU_natAdd_natAdd]
        exact hDiag2 i2 hi2q

/-! ### Full row rank and existence of `Factor` -/

/-- A matrix `A` has full row rank if its rows are linearly independent (`v ᵥ* A = 0 → v = 0`). -/
def FullRowRank {m p : ℕ} (A : _root_.Matrix (Fin m) (Fin p) K) : Prop :=
  ∀ v : Fin m → K, Matrix.vecMul v A = 0 → v = 0

lemma fullRowRank_of_det_ne_zero {n : ℕ} {M : _root_.Matrix (Fin n) (Fin n) K}
    (hM : M.det ≠ 0) : FullRowRank M := by
  intro v hv
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have h1 : Matrix.vecMul (Matrix.vecMul v M) M⁻¹ = 0 := by rw [hv, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hunit, Matrix.vecMul_one] at h1
  exact h1

lemma vecMul_append_blocks {h p : ℕ} (u v : Fin h → K)
    (A : _root_.Matrix (Fin (h + h)) (Fin p) K) :
    Matrix.vecMul (Fin.append u v) A =
      Matrix.vecMul u (topRows A) + Matrix.vecMul v (bottomRows A) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, topRows, bottomRows, Matrix.submatrix_apply, id_eq]

lemma fullRowRank_topRows {h p : ℕ} {A : _root_.Matrix (Fin (h + h)) (Fin p) K}
    (hA : FullRowRank A) : FullRowRank (topRows A) := by
  intro u hu
  have h0 : Matrix.vecMul (Fin.append u (0 : Fin h → K)) A = 0 := by
    rw [vecMul_append_blocks, hu, Matrix.zero_vecMul, add_zero]
  have happ := hA (Fin.append u 0) h0
  funext i
  have hi := congrFun happ (Fin.castAdd h i)
  simpa [Fin.append_left] using hi

lemma isUnitLowerTriangular_det_ne_zero {m : ℕ} {L : _root_.Matrix (Fin m) (Fin m) K}
    (hL : IsUnitLowerTriangular L) : L.det ≠ 0 := by
  have h63 := (AHU.Matrix.lemma_6_3 L (Or.inr hL.1)).2
  rw [h63]
  intro i
  rw [hL.2 i]
  exact one_ne_zero

lemma factor_exists :
    ∀ k : ℕ, ∀ {m p : ℕ} (_hm : m = 2 ^ k) (_hmp : m ≤ p)
      (A : _root_.Matrix (Fin m) (Fin p) K), FullRowRank A →
      ∃ L U P, Factor A L U P := by
  intro k
  induction k with
  | zero =>
    intro m p hm hmp A hA
    subst hm
    have h1ne : (fun _ : Fin (2 ^ 0) => (1 : K)) ≠ 0 := by
      intro h
      exact one_ne_zero (congrFun h 0)
    have hvm : Matrix.vecMul (fun _ : Fin (2 ^ 0) => (1 : K)) A ≠ 0 :=
      fun h0 => h1ne (hA _ h0)
    obtain ⟨c, hc⟩ : ∃ c : Fin p, A 0 c ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hvm
      ext j
      simp [Matrix.vecMul, dotProduct, hall j]
    exact ⟨1, A * swapCols c, swapCols c, Factor.base A c hc⟩
  | succ k ih =>
    intro m p hm hmp A hA
    set h := 2 ^ k
    have hm_eq : m = h + h := by rw [hm, pow_succ, mul_two]
    have hp_eq : p = h + (p - h) := by omega
    have hq_ge : h ≤ p - h := by omega
    subst hm_eq
    generalize hq_def : p - h = q at hp_eq hq_ge
    subst hp_eq
    -- Step 6: recursive call on topRows A
    have htop_rank : FullRowRank (topRows A) := fullRowRank_topRows hA
    rcases ih rfl (by omega) (topRows A) htop_rank with ⟨L1, U1, P1, h6⟩
    rcases factor_sound h6 with ⟨hL1, hU1, hP1, hEq1, hDiag1⟩
    -- Step 9: E = firstCols U1 is nonsingular by Lemma 6.3
    set E := firstCols U1
    have hE_upper : IsUpperTriangular E := fun i j hij =>
      hU1 i (Fin.castAdd q j) (by simpa using hij)
    have hE_det : E.det ≠ 0 := by
      rw [(AHU.Matrix.lemma_6_3 E (Or.inl hE_upper)).2]
      intro i
      exact hDiag1 i (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right h q))
    have h9 : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_det
    -- Step 11: G' has full row rank
    set D := bottomRows A * P1⁻¹
    set F := firstCols D
    set G := D - F * E⁻¹ * U1
    set G' := lastCols G
    have hG_first : firstCols G = 0 := by
      simp only [G, firstCols_sub, firstCols_mul, Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul E h9, Matrix.mul_one]
      exact sub_self F
    have hG'_rank : FullRowRank G' := by
      intro v hv
      -- First show v ᵥ* G = 0
      have hvG : Matrix.vecMul v G = 0 := by
        ext j
        refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
        · have hj : Matrix.vecMul v G (Fin.castAdd q j1) = Matrix.vecMul v (firstCols G) j1 := rfl
          rw [hj, hG_first, Matrix.vecMul_zero]; rfl
        · have hj : Matrix.vecMul v G (Fin.natAdd h j2) = Matrix.vecMul v G' j2 := rfl
          rw [hj, hv]; rfl
      -- Express U1 = L1⁻¹ * topRows A * P1⁻¹
      have hL1_unit : IsUnit L1.det := isUnit_iff_ne_zero.mpr (isUnitLowerTriangular_det_ne_zero hL1)
      have hU1_eq : U1 = L1⁻¹ * topRows A * P1⁻¹ := by
        rw [hEq1, Matrix.mul_assoc, Matrix.mul_assoc, isPermutationMatrix_mul_inv hP1,
          Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L1 hL1_unit, Matrix.one_mul]
      -- Combine into (Fin.append u v ᵥ* A) ᵥ* P1⁻¹ = 0
      set u : Fin h → K := -(Matrix.vecMul v (F * E⁻¹ * L1⁻¹))
      have hvG' : Matrix.vecMul (Matrix.vecMul (Fin.append u v) A) P1⁻¹ = 0 := by
        rw [vecMul_append_blocks, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
        have hu_term : Matrix.vecMul u (topRows A * P1⁻¹) = -(Matrix.vecMul v (F * E⁻¹ * U1)) := by
          simp only [u, Matrix.neg_vecMul, Matrix.vecMul_vecMul, hU1_eq, Matrix.mul_assoc]
        rw [hu_term]
        have hsub : -(Matrix.vecMul v (F * E⁻¹ * U1)) + Matrix.vecMul v D =
            Matrix.vecMul v (D - F * E⁻¹ * U1) := by
          rw [Matrix.vecMul_sub, sub_eq_add_neg]
          exact add_comm _ _
        simpa [D, G] using hsub.trans hvG
      have hA_zero : Matrix.vecMul (Fin.append u v) A = 0 := by
        have h1 := congrArg (fun w => Matrix.vecMul w P1) hvG'
        rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
          isPermutationMatrix_inv_mul hP1, Matrix.mul_one] at h1
        exact h1
      have happ := hA (Fin.append u v) hA_zero
      funext i
      have hi := congrFun happ (Fin.natAdd h i)
      rw [Fin.append_right] at hi
      exact hi
    rcases ih rfl hq_ge G' hG'_rank with ⟨L2, U2, P2, h11⟩
    exact ⟨_, _, _, Factor.step A L1 U1 P1 L2 U2 P2 h6 h9 h11⟩

end Theorem63Proof

theorem solution {K : Type*} [Field K] {n : ℕ} (hn : ∃ k : ℕ, n = 2 ^ k)
    (M : _root_.Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    (∃ L U P, Factor M L U P) ∧
    ∀ L U P, Factor M L U P →
      IsUnitLowerTriangular L ∧ IsUpperTriangular U ∧ IsPermutationMatrix P ∧
        M = L * U * P := by
  refine ⟨?_, ?_⟩
  · rcases hn with ⟨k, hk⟩
    exact Theorem63Proof.factor_exists k hk le_rfl M
      (Theorem63Proof.fullRowRank_of_det_ne_zero hM)
  · intro L U P hF
    rcases Theorem63Proof.factor_sound hF with ⟨hL, hU, hP, hEq, _⟩
    exact ⟨hL, hU, hP, hEq⟩
