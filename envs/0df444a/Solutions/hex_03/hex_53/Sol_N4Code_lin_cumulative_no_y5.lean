-- Prove2me | solution 1 for N4Code.lin_cumulative_no_y5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:06.32482+00:00
-- url     : https://prove2.me/submissions/dd6dc746-d0a5-4c05-a98a-791d0fa362f5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_54.hex_32.Thm_N4Code_lin_y_mem
import Theorems.hex_2e.hex_25.Thm_N4Code_linY1_Y2_disjoint
import Theorems.hex_2f.hex_54.Thm_N4Code_linY2_Y3_disjoint
import Theorems.hex_c4.hex_d1.Thm_N4Code_linY1_Y4_disjoint
import Theorems.hex_90.hex_68.Thm_N4Code_linY3_Y4_disjoint
import Theorems.hex_6a.hex_f9.Thm_N4Code_lin_y_rel_1
import Theorems.hex_c3.hex_f2.Thm_N4Code_lin_y_rel_2
import Theorems.hex_e5.hex_30.Thm_N4Code_lin_y_rel_3
import Theorems.hex_7d.hex_e7.Thm_N4Code_lin_y_rel_4
import Theorems.hex_81.hex_97.Thm_N4Code_compare_bij
import Theorems.hex_76.hex_40.Thm_N4Code_compare_bij_eq
import Theorems.hex_c2.hex_f3.Thm_N4Code_compare_bij_strict


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (h5 : ∀ y : Word n, ¬ linY5 C t y) :
    UniversalBetter C' C ∧
      (UniversalEqual C' C ↔ ∀ y : Word n, ¬ linY3 C t y) := by
  let S : Finset (Word n) := Finset.univ.filter (linY3 C t)
  have hgt : ∀ y : Word n, y ∈ S → dCode C y > dCode C' (linG1 C t y) := by
    intro y hy
    have h3 : linY3 C t y := (Finset.mem_filter.mp hy).2
    have h := (lin_y_rel_3 C C' t hcol hcol' hsame h3).2
    have h3' : gY3 (linO C) (linP C) t y := h3
    simp [linG1, gG1, h3']
    omega
  have heq : ∀ y : Word n, y ∉ S → dCode C y = dCode C' (linG1 C t y) := by
    intro y hy
    have h3 : ¬ linY3 C t y := by
      intro h3
      exact hy (Finset.mem_filter.mpr ⟨by simp, h3⟩)
    have hy14 : linY1 C t y ∨ linY2 C t y ∨ linY4 C t y := by
      rcases lin_y_mem C t y with hy' | hy' | hy' | hy' | hy'
      · exact Or.inl hy'
      · exact Or.inr (Or.inl hy')
      · exfalso; exact h3 hy'
      · exact Or.inr (Or.inr hy')
      · exfalso; exact h5 y hy'
    rcases hy14 with hy1 | hy2 | hy4
    · have h := lin_y_rel_1 C C' t hcol hcol' hsame hy1
      have hy1' : gY1 (linO C) (linP C) t y := hy1
      simp [linG1, gG1, hy1', h.1]
    · have h1 : ¬ linY1 C t y := fun hy1 => linY1_Y2_disjoint C t y ⟨hy1, hy2⟩
      have h3' : ¬ linY3 C t y := fun hy3 => linY2_Y3_disjoint C t y ⟨hy2, hy3⟩
      have h1' : ¬ gY1 (linO C) (linP C) t y := h1
      have h3'' : ¬ gY3 (linO C) (linP C) t y := h3'
      have hg1 : linG1 C t y = flipBit t y := by
        simp [linG1, gG1, h1', h3'']
      rw [hg1]
      exact (lin_y_rel_2 C C' t hcol hcol' hsame hy2).1
    · have h1 : ¬ linY1 C t y := fun hy1 => linY1_Y4_disjoint C t y ⟨hy1, hy4⟩
      have h3' : ¬ linY3 C t y := fun hy3 => linY3_Y4_disjoint C t y ⟨hy3, hy4⟩
      have h1' : ¬ gY1 (linO C) (linP C) t y := h1
      have h3'' : ¬ gY3 (linO C) (linP C) t y := h3'
      have hg1 : linG1 C t y = flipBit t y := by
        simp [linG1, gG1, h1', h3'']
      rw [hg1]
      exact (lin_y_rel_4 C C' t hcol hcol' hsame hy4).2.1
  constructor
  · exact compare_bij C C' S (linG1Equiv C t) hgt heq
  · constructor
    · intro heq2 y h3
      have hne : ∃ y : Word n, y ∈ S := ⟨y, Finset.mem_filter.mpr ⟨by simp, h3⟩⟩
      have hstrict := compare_bij_strict C C' S (linG1Equiv C t) hgt heq hne
      have hgt' : lambda C' (1 / 4 : ℝ) > lambda C (1 / 4) :=
        hstrict (1 / 4) (by norm_num) (by norm_num)
      have heq' : lambda C' (1 / 4 : ℝ) = lambda C (1 / 4) :=
        heq2 (1 / 4) (by norm_num) (by norm_num)
      exact (lt_irrefl _ (hgt'.trans_eq heq')).elim
    · intro hy3
      have heqall : ∀ y : Word n, dCode C y = dCode C' (linG1 C t y) := by
        intro y
        by_cases hy : y ∈ S
        · exact False.elim (hy3 y (Finset.mem_filter.mp hy).2)
        · exact heq y hy
      exact compare_bij_eq C C' (linG1Equiv C t) heqall
end N4Code
