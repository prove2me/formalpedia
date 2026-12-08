-- Prove2me | solution 1 for GroupIsoDepth.LowerBounds.lemma_5_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T02:55:44.615953+00:00
-- url     : https://prove2.me/submissions/5b341289-cad8-424f-aa63-afc6ee95f3d6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d4.hex_60.Def_GroupIsoDepth_LowerBounds_RowCubes
import Theorems.hex_6c.hex_d7.Thm_GroupIsoDepth_LowerBounds_theorem_5_7

set_option linter.unusedVariables false

namespace GI59
open GroupIsoDepth.LowerBounds Module

variable {F : Type*} [Field F] {k : ℕ}

/-- Replacing one row changes the rank by at most one (upwards). -/
lemma rank_update (M : Matrix (Fin k) (Fin k) F) (i : Fin k) (v : Fin k → F) :
    (M.updateRow i v).rank ≤ M.rank + 1 := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span F (Set.range (Matrix.row (M.updateRow i v))) ≤
      Submodule.span F (Set.range M.row) ⊔ Submodule.span F {v} := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      apply Submodule.mem_sup_right
      apply Submodule.subset_span
      simp [Matrix.row, Matrix.updateRow_self]
    · apply Submodule.mem_sup_left
      apply Submodule.subset_span
      refine ⟨j, ?_⟩
      simp [Matrix.row, Matrix.updateRow_ne hj]
  calc _ ≤ finrank F (Submodule.span F (Set.range M.row) ⊔ Submodule.span F {v} :
          Submodule F (Fin k → F)) := Submodule.finrank_mono hle
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by
        apply Nat.add_le_add_left
        have := finrank_span_le_card (R := F) ({v} : Set (Fin k → F))
        simpa using this

/-- Interpolation: first `t` rows from `Y`, the rest from `X`. -/
def Z (X Y : Matrix (Fin k) (Fin k) F) (t : ℕ) : Matrix (Fin k) (Fin k) F :=
  fun j => if j.val < t then Y j else X j

lemma Z_mem (A : Fin k → AffineSubspace F (Fin k → F)) (X Y : Matrix (Fin k) (Fin k) F)
    (hX : X ∈ rowCube A) (hY : Y ∈ rowCube A) (t : ℕ) : Z X Y t ∈ rowCube A := by
  intro j; unfold Z; split_ifs
  · exact hY j
  · exact hX j

lemma Z_zero (X Y : Matrix (Fin k) (Fin k) F) : Z X Y 0 = X := by
  funext j; simp [Z]

lemma Z_k (X Y : Matrix (Fin k) (Fin k) F) : Z X Y k = Y := by
  funext j; simp [Z, j.isLt]

lemma Z_succ (X Y : Matrix (Fin k) (Fin k) F) (t : ℕ) :
    (Z X Y (t + 1)).rank ≤ (Z X Y t).rank + 1 := by
  by_cases ht : t < k
  · have : Z X Y (t + 1) = (Z X Y t).updateRow ⟨t, ht⟩ (Y ⟨t, ht⟩) := by
      funext j
      by_cases hj : j = ⟨t, ht⟩
      · subst hj; rw [Matrix.updateRow_self]; simp [Z]
      · rw [Matrix.updateRow_ne hj]
        have : j.val ≠ t := fun h => hj (Fin.ext h)
        simp only [Z]
        by_cases h1 : j.val < t
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    rw [this]; exact rank_update _ _ _
  · have : Z X Y (t + 1) = Z X Y t := by
      funext j; simp only [Z]
      rw [if_pos (by omega), if_pos (by omega)]
    rw [this]; omega

theorem part1 (A : Fin k → AffineSubspace F (Fin k → F)) :
    ∀ X ∈ rowCube A, ∀ Y ∈ rowCube A, ∀ r : ℕ, X.rank ≤ r → r ≤ Y.rank →
      ∃ Z ∈ rowCube A, Z.rank = r := by
  classical
  intro X hX Y hY r h1 h2
  have hex : ∃ t, r ≤ (Z X Y t).rank := ⟨k, by rw [Z_k]; exact h2⟩
  let t := Nat.find hex
  have ht : r ≤ (Z X Y t).rank := Nat.find_spec hex
  refine ⟨Z X Y t, Z_mem A X Y hX hY t, ?_⟩
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · rw [h0, Z_zero] at ht ⊢; omega
  · have hprev : ¬ r ≤ (Z X Y (t - 1)).rank := Nat.find_min hex (by omega)
    have := Z_succ X Y (t - 1)
    rw [Nat.sub_add_cancel h0] at this
    omega

/-- The row-cube as an affine subspace. -/
def cubeSub (A : Fin k → AffineSubspace F (Fin k → F)) :
    AffineSubspace F (Matrix (Fin k) (Fin k) F) where
  carrier := rowCube A
  smul_vsub_vadd_mem' := by
    intro c p1 p2 p3 h1 h2 h3 j
    have := (A j).smul_vsub_vadd_mem c (h1 j) (h2 j) (h3 j)
    exact this

theorem main (A : Fin k → AffineSubspace F (Fin k → F)) :
    (∀ X ∈ rowCube A, ∀ Y ∈ rowCube A, ∀ r : ℕ, X.rank ≤ r → r ≤ Y.rank →
      ∃ Z ∈ rowCube A, Z.rank = r) ∧
    (∀ s : ℕ, (∃ X ∈ rowCube A, X.rank = s) → (∀ X ∈ rowCube A, X.rank ≠ s + 1) →
      (∀ X ∈ rowCube A, X.rank ≤ s) ∧
        Module.finrank F (affineSpan F (rowCube A)).direction ≤ k * s) := by
  refine ⟨part1 A, fun s ⟨X₀, hX₀, hs⟩ hno => ?_⟩
  have hall : ∀ X ∈ rowCube A, X.rank ≤ s := by
    intro X hX
    by_contra h
    obtain ⟨Z, hZ, hr⟩ := part1 A X₀ hX₀ X hX (s + 1) (by omega) (by omega)
    exact hno Z hZ hr
  refine ⟨hall, ?_⟩
  have hspan : affineSpan F (rowCube A) = cubeSub A := AffineSubspace.affineSpan_coe (cubeSub A)
  rw [hspan]
  exact theorem_5_7 k s (cubeSub A) (fun M hM => hall M hM)

end GI59

open GroupIsoDepth.LowerBounds in
theorem solution {F : Type*} [Field F] (k : ℕ) (A : Fin k → AffineSubspace F (Fin k → F)) :
    (∀ X ∈ rowCube A, ∀ Y ∈ rowCube A, ∀ r : ℕ, X.rank ≤ r → r ≤ Y.rank →
      ∃ Z ∈ rowCube A, Z.rank = r) ∧
    (∀ s : ℕ, (∃ X ∈ rowCube A, X.rank = s) → (∀ X ∈ rowCube A, X.rank ≠ s + 1) →
      (∀ X ∈ rowCube A, X.rank ≤ s) ∧
        Module.finrank F (affineSpan F (rowCube A)).direction ≤ k * s) :=
  GI59.main A

