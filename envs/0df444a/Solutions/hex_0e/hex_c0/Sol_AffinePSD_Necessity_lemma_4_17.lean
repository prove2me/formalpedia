-- Prove2me | solution 1 for AffinePSD.Necessity.lemma_4_17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:01:07.572834+00:00
-- url     : https://prove2.me/submissions/76a07498-5fa4-41dc-b610-9bd723c7630b

import Mathlib
import Definitions.hex_d5.hex_d4.Def_AffinePSD_Necessity_Cone

open AffinePSD.Necessity

theorem lemma_4_17_diff {d : ℕ} : Differentiable ℝ (fun x : Mat d => (Matrix.of x).det) := by
  have : (fun x : Mat d => (Matrix.of x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, x (σ i) i := by
    funext x; rw [Matrix.det_apply]; simp [Units.smul_def, Matrix.of_apply]
  rw [this]; fun_prop

theorem lemma_4_17_row {d : ℕ} (z : Mat d) (i j : Fin d) (t : ℝ) :
    (Matrix.of (z + t • E i j)).det =
      (Matrix.of z).det + t * ((Matrix.of z).updateRow i (Pi.single j 1)).det := by
  have h : Matrix.of (z + t • E i j) =
      (Matrix.of z).updateRow i (Matrix.of z i + t • Pi.single j 1) := by
    ext a b
    by_cases ha : a = i
    · subst ha; by_cases hb : b = j
      · subst hb; simp [E]
      · simp [E, hb]
    · simp [E, ha]
  rw [h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  congr 2
  ext a b
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

theorem lemma_4_17_line {d : ℕ} (h : Mat d → ℝ) (z v : Mat d) (hd : DifferentiableAt ℝ h z)
    (a b : ℝ) (hab : ∀ t : ℝ, h (z + t • v) = a + t * b) : fderiv ℝ h z v = b := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have h1 : HasDerivAt (fun t : ℝ => h (z + t • v)) (fderiv ℝ h z v) 0 := by
    have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) hl (by simp)
    exact this
  have h2 : HasDerivAt (fun t : ℝ => h (z + t • v)) b 0 := by
    simp_rw [hab]; simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  exact h1.unique h2

/-- `D z = det (updateRow z i e_j)`. -/
noncomputable def lemma_4_17_D {d : ℕ} (i j : Fin d) (z : Mat d) : ℝ :=
  ((Matrix.of z).updateRow i (Pi.single j 1)).det

theorem lemma_4_17_D_eq {d : ℕ} (i j : Fin d) (z : Mat d) :
    lemma_4_17_D i j z = (Matrix.of (z + E i j)).det - (Matrix.of z).det := by
  have := lemma_4_17_row z i j 1
  simp only [one_smul, one_mul] at this
  rw [this, lemma_4_17_D]; ring

theorem lemma_4_17_D_diff {d : ℕ} (i j : Fin d) : Differentiable ℝ (lemma_4_17_D (d := d) i j) := by
  have : lemma_4_17_D (d := d) i j = fun z => (Matrix.of (z + E i j)).det - (Matrix.of z).det := by
    funext z; exact lemma_4_17_D_eq i j z
  rw [this]
  exact (lemma_4_17_diff.comp (differentiable_id.add_const _)).sub lemma_4_17_diff

theorem lemma_4_17_first {d : ℕ} (i j : Fin d) :
    (fun z : Mat d => fderiv ℝ (fun x : Mat d => (Matrix.of x).det) z (E i j)) =
      lemma_4_17_D i j := by
  funext z
  exact lemma_4_17_line _ z _ (lemma_4_17_diff z) _ _ (fun t => lemma_4_17_row z i j t)

theorem solution {d : ℕ} (y : Mat d) (hy : PSD y) (hdiag : ∀ i j : Fin d, i ≠ j → y i j = 0) :
    (∀ i j : Fin d, fderiv ℝ (fun x : Mat d => (Matrix.of x).det) y (E i j) =
      if i = j then ∏ k ∈ Finset.univ.erase i, y k k else 0) ∧
    (∀ i j : Fin d, i < j →
      fderiv ℝ (fun z : Mat d => fderiv ℝ (fun x : Mat d => (Matrix.of x).det) z (E i j)) y (E j i) =
        - ∏ k ∈ (Finset.univ.erase i).erase j, y k k) ∧
    (∀ i j : Fin d, i ≤ j →
      fderiv ℝ (fun z : Mat d => fderiv ℝ (fun x : Mat d => (Matrix.of x).det) z (E i j)) y (E i j) =
        0) := by
  refine ⟨fun i j => ?_, fun i j hij => ?_, fun i j _ => ?_⟩
  · have := congrFun (lemma_4_17_first (d := d) i j) y
    rw [this, lemma_4_17_D]
    split_ifs with h
    · subst h
      have hM : (Matrix.of y).updateRow i (Pi.single i 1) =
          Matrix.diagonal (Function.update (fun k => y k k) i 1) := by
        ext a b
        by_cases ha : a = i
        · subst ha; by_cases hb : b = a
          · subst hb; simp
          · simp [hb, Matrix.diagonal_apply, Ne.symm hb]
        · by_cases hb : a = b
          · subst hb; simp [ha]
          · simp [ha, hb, hdiag a b hb, Matrix.diagonal_apply]
      rw [hM, Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self, one_mul]
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    · apply Matrix.det_eq_zero_of_column_eq_zero i
      intro k
      by_cases hk : k = i
      · subst hk; simp [Ne.symm h]
      · simp [hk, hdiag k i hk]
  · rw [lemma_4_17_first]
    have hne : i ≠ j := ne_of_lt hij
    refine lemma_4_17_line _ y _ (lemma_4_17_D_diff i j y) (lemma_4_17_D i j y)
      (((Matrix.of y).updateRow i (Pi.single j 1)).updateRow j (Pi.single i 1)).det ?_ |>.trans ?_
    · intro t
      set M := (Matrix.of y).updateRow i (Pi.single j 1) with hMdef
      have h1 : (Matrix.of (y + t • E j i)).updateRow i (Pi.single j 1) =
          Matrix.of ((fun a b => M a b) + t • E j i) := by
        ext a b
        by_cases ha : a = i
        · subst ha; simp [hMdef, E, hne]
        · simp [hMdef, ha]
      have h2 := lemma_4_17_row (fun a b => M a b) j i t
      have h3 : Matrix.of (fun a b => M a b) = M := rfl
      rw [h3] at h2
      rw [lemma_4_17_D, h1, h2]
      rfl
    · set N := ((Matrix.of y).updateRow i (Pi.single j 1)).updateRow j (Pi.single i 1)
      have hP := Matrix.det_permute (Equiv.swap i j) N
      have hS : N.submatrix (Equiv.swap i j) id =
          Matrix.diagonal (fun k => if k = i ∨ k = j then 1 else y k k) := by
        ext a b
        by_cases hai : a = i
        · subst hai
          by_cases hb : b = a
          · subst hb; simp [N, Equiv.swap_apply_left, Matrix.updateRow_apply]
          · simp [N, Equiv.swap_apply_left, Matrix.updateRow_apply, Pi.single_apply, hb,
              Matrix.diagonal_apply, Ne.symm hb]
        · by_cases haj : a = j
          · subst haj
            by_cases hb : b = a
            · subst hb; simp [N, Equiv.swap_apply_right, Matrix.updateRow_apply, hne]
            · simp [N, Equiv.swap_apply_right, Matrix.updateRow_apply, Pi.single_apply, hb,
                Matrix.diagonal_apply, Ne.symm hb, hne]
          · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne hai haj]
            by_cases hb : a = b
            · subst hb; simp [N, Matrix.updateRow_apply, hai, haj]
            · simp [N, Matrix.updateRow_apply, hai, haj, hb, hdiag a b hb, Matrix.diagonal_apply]
      rw [hS, Matrix.det_diagonal, Equiv.Perm.sign_swap hne] at hP
      have hprod : (∏ k, (if k = i ∨ k = j then (1:ℝ) else y k k)) =
          ∏ k ∈ (Finset.univ.erase i).erase j, y k k := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ j⟩)]
        simp only [true_or, or_true, if_true, one_mul]
        refine Finset.prod_congr rfl (fun k hk => ?_)
        have hkj := Finset.ne_of_mem_erase hk
        have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [hki, hkj]
      rw [hprod] at hP
      push_cast at hP
      linarith
  · rw [lemma_4_17_first]
    refine lemma_4_17_line _ y _ (lemma_4_17_D_diff i j y) (lemma_4_17_D i j y) 0 ?_
    intro t
    simp only [mul_zero, add_zero, lemma_4_17_D]
    congr 1
    ext a b
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha, E]
