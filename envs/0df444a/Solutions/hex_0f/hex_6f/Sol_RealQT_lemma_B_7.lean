-- Prove2me | solution 1 for RealQT.lemma_B_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:29:05.229074+00:00
-- url     : https://prove2.me/submissions/6764b56d-a73d-49c5-9930-133940415d01

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_13.hex_b1.Thm_RealQT_corollary_B_6

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-- `(A ⊗ 1)(B ⊗ C) = AB ⊗ C`. -/
private lemma kron_one_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (A ⊗ₖ (1 : Matrix β β ℝ)) * (B ⊗ₖ C) = (A * B) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `(B ⊗ C)(A ⊗ 1) = BA ⊗ C`. -/
private lemma mul_kron_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (B ⊗ₖ C) * (A ⊗ₖ (1 : Matrix β β ℝ)) = (B * A) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- `(-A) ⊗ B = -(A ⊗ B)`. -/
private lemma neg_kron {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

/-- Negation commutes with reindexing (forward direction, for rewriting). -/
private lemma neg_submatrix' {α β : Type*} (A : Matrix α α ℝ) (f g : β → α) :
    -(A.submatrix f g) = (-A).submatrix f g := by
  ext i j
  simp

/-- Padding by zero extra folds is the identity. -/
private lemma pad_zero (k : ℕ) (X : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) :
    Matrix.reindex (phaseAppend k 0) (phaseAppend k 0)
      (X ⊗ₖ (1 : Matrix (Fin 0 → Fin 2) (Fin 0 → Fin 2) ℝ)) = X := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have h1 : (1 : Matrix (Fin 0 → Fin 2) (Fin 0 → Fin 2) ℝ) ((phaseAppend k 0).symm x).2
      ((phaseAppend k 0).symm y).2 = 1 := by
    have e : ((phaseAppend k 0).symm x).2 = ((phaseAppend k 0).symm y).2 := Subsingleton.elim _ _
    rw [e, Matrix.one_apply_eq]
  rw [h1, mul_one]
  congr 1 <;> funext i <;> simp [phaseAppend]

theorem solution (k m : ℕ) (hk : 1 ≤ k) :
    let pad : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ →
        Matrix (Fin (k + m) → Fin 2) (Fin (k + m) → Fin 2) ℝ :=
      fun X => Matrix.reindex (phaseAppend k m) (phaseAppend k m)
        (X ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ))
    (pad (Ibar k) * Ibar (k + m) = Ibar (k + m) * Ibar (k + m) ∧
      Ibar (k + m) * pad (Ibar k) = Ibar (k + m) * Ibar (k + m)) ∧
    (pad (Jbar k) * Jbar (k + m) = Jbar (k + m) * Jbar (k + m) ∧
      Jbar (k + m) * pad (Jbar k) = Jbar (k + m) * Jbar (k + m)) ∧
    (pad (Ibar k) * Jbar (k + m) = Jbar (k + m) ∧ Jbar (k + m) * pad (Ibar k) = Jbar (k + m)) ∧
    (pad (Jbar k) * Ibar (k + m) = Jbar (k + m) ∧ Ibar (k + m) * pad (Jbar k) = Jbar (k + m)) := by
  intro pad
  obtain ⟨⟨hI2, hJ2, hJI, hIJ⟩, -⟩ := proposition_B_3 k hk
  have hII : Ibar k * Ibar k = Ibar k := hI2.symm
  have hIJ' : Ibar k * Jbar k = Jbar k := hIJ.symm
  have hJI' : Jbar k * Ibar k = Jbar k := hJI.symm
  have hJJ : Jbar k * Jbar k = -Ibar k := by rw [hJ2, neg_neg]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hp : ∀ X, pad X = X := pad_zero k
    simp only [hp]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨hIJ', hJI'⟩, ⟨hJI', hIJ'⟩⟩
  · obtain ⟨⟨hI2', hJ2', -, -⟩, -⟩ := proposition_B_3 (k + m) (by omega)
    have hII2 : Ibar (k + m) * Ibar (k + m) = Ibar (k + m) := hI2'.symm
    have hJJ2 : Jbar (k + m) * Jbar (k + m) = -Ibar (k + m) := by rw [hJ2', neg_neg]
    obtain ⟨hIk, hJk⟩ := corollary_B_6 k m hk hm
    simp only [pad]
    rw [hII2, hJJ2, hIk, hJk]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, neg_submatrix']
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> congr 1 <;>
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, kron_one_mul, mul_kron_one, hII, hIJ', hJI', hJJ, neg_kron] <;>
      module
