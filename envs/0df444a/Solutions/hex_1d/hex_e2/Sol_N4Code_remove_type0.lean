-- Prove2me | solution 1 for N4Code.remove_type0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:51.325089+00:00
-- url     : https://prove2.me/submissions/5d841e95-e2cf-449d-86ca-563d39fbd541

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_60.hex_cf.Thm_N4Code_columns07_replace_of_le7
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_9c.hex_72.Thm_N4Code_exists_col0_of_count_pos
import Theorems.hex_9e.hex_c8.Thm_N4Code_universalBetter_refl
import Theorems.hex_87.hex_40.Thm_N4Code_universalBetter_trans
import Theorems.hex_6c.hex_14.Thm_N4Code_zero_column
import Theorems.hex_77.hex_8d.Thm_N4Code_zero_column_strict


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    ∃ C' : Code n, UniversalBetter C' C ∧ Columns07 C' ∧ count C' 0 = 0 := by
  let P : ℕ → Prop := fun m => ∀ C₀ : Code n, Columns07 C₀ → count C₀ 0 = m →
      ∃ C' : Code n, UniversalBetter C' C₀ ∧ Columns07 C' ∧ count C' 0 = 0
  have hP : ∀ m : ℕ, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro C₀ h07₀ hcnt₀
      by_cases hz : count C₀ 0 = 0
      · exact ⟨C₀, universalBetter_refl C₀, h07₀, hz⟩
      · have hpos : 0 < count C₀ 0 := by omega
        by_cases hC0 : ∃ C0 : Code n, Equivalent C₀ C0 ∧ C0form C0
        · rcases exists_col0_of_count_pos C₀ (by omega : 1 ≤ count C₀ 0) with ⟨t, ht⟩
          let C₁ : Code n := replaceColumn C₀ t col3
          have heq : UniversalEqual C₁ C₀ := zero_column C₀ t ht hC0 col3
          have hbetter : UniversalBetter C₁ C₀ := by
            intro ε hε0 hε1
            exact le_of_eq (heq ε hε0 hε1).symm
          have h07₁ : Columns07 C₁ := columns07_replace_of_le7 C₀ h07₀ t col3 (by decide)
          have hcnt₁ : count C₁ 0 = count C₀ 0 - 1 := by
            rw [count_replace_dec C₀ t col3 0 (by rw [ht]; decide) (by decide)]
          have hlt : count C₁ 0 < m := by omega
          rcases ih (count C₁ 0) hlt C₁ h07₁ rfl with ⟨C', hb, h07', hcnt'⟩
          exact ⟨C', universalBetter_trans hb hbetter, h07', hcnt'⟩
        · rcases zero_column_strict C₀ (by omega : count C₀ 0 ≥ 1) hC0 with
            ⟨t, ht, s', hs', hstrict⟩
          let C₁ : Code n := replaceColumn C₀ t s'
          have hbetter : UniversalBetter C₁ C₀ := by
            intro ε hε0 hε1
            exact le_of_lt (hstrict ε hε0 hε1)
          have hs'_le7 : colVal s' ≤ 7 := by
            rcases hs' with h3 | h5 | h6
            · rw [h3]; norm_num
            · rw [h5]; norm_num
            · rw [h6]; norm_num
          have h07₁ : Columns07 C₁ := columns07_replace_of_le7 C₀ h07₀ t s' hs'_le7
          have hcnt₁ : count C₁ 0 = count C₀ 0 - 1 := by
            rw [count_replace_dec C₀ t s' 0 (by rw [ht]; decide) (by
              rcases hs' with h3 | h5 | h6
              · rw [h3]; norm_num
              · rw [h5]; norm_num
              · rw [h6]; norm_num)]
          have hlt : count C₁ 0 < m := by omega
          rcases ih (count C₁ 0) hlt C₁ h07₁ rfl with ⟨C', hb, h07', hcnt'⟩
          exact ⟨C', universalBetter_trans hb hbetter, h07', hcnt'⟩
  exact hP (count C 0) C h07 rfl
end N4Code
