-- Prove2me | solution 1 for N4Code.linear_zero_to_nozero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:01.292392+00:00
-- url     : https://prove2.me/submissions/daecea3b-ed98-4e5f-9e6d-40568a817bfc

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_a1.hex_1f.Thm_N4Code_universalStrictBetter_trans
import Theorems.hex_62.hex_fe.Thm_N4Code_universalBetter_of_strict
import Theorems.hex_a1.hex_e8.Thm_N4Code_universalBetter_of_equal
import Theorems.hex_58.hex_fc.Thm_N4Code_isLinear_replace_0
import Theorems.hex_c0.hex_2a.Thm_N4Code_zero_column_all_odd
import Theorems.hex_3f.hex_4e.Thm_N4Code_col0_ne_of_colVal_356
import Theorems.hex_ea.hex_78.Thm_N4Code_count_replace_0_nonzero
import Theorems.hex_9c.hex_72.Thm_N4Code_exists_col0_of_count_pos
import Theorems.hex_aa.hex_c3.Thm_N4Code_two_zero_columns
import Theorems.hex_87.hex_40.Thm_N4Code_universalBetter_trans
import Theorems.hex_77.hex_8d.Thm_N4Code_zero_column_strict


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (D : Code n) (hlin : IsLinear D) (hz : count D 0 ≥ 1) :
    ∃ D' : Code n, IsLinear D' ∧ count D' 0 = 0 ∧ UniversalBetter D' D ∧
      (UniversalStrictBetter D' D ∨ (Odd (count D' 3) ∧ Odd (count D' 5) ∧ Odd (count D' 6))) := by
  have hmain : ∀ c : ℕ, ∀ D : Code n, IsLinear D → count D 0 = c → 1 ≤ count D 0 →
      ∃ D' : Code n, IsLinear D' ∧ count D' 0 = 0 ∧ UniversalBetter D' D ∧
        (UniversalStrictBetter D' D ∨ (Odd (count D' 3) ∧ Odd (count D' 5) ∧ Odd (count D' 6))) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro D hlin hcount hpos
      by_cases h0 : count D 0 = 0
      · exfalso
        omega
      · by_cases h1 : count D 0 = 1
        · -- exactly one zero column
          by_cases hC0 : ∃ C0 : Code n, Equivalent D C0 ∧
              count C0 0 + count C0 5 + count C0 6 = n ∧ Odd (count C0 5) ∧ Odd (count C0 6)
          · rcases exists_col0_of_count_pos D (by omega : 1 ≤ count D 0) with ⟨t, ht⟩
            rcases zero_column_all_odd hlin h1 t ht hC0 with ⟨D₁, hlin₁, hcount₁, heq, hallodd⟩
            exact ⟨D₁, hlin₁, hcount₁, universalBetter_of_equal heq, Or.inr hallodd⟩
          · rcases zero_column_strict D (by omega : count D 0 ≥ 1) hC0 with ⟨t, ht, s', hs', hstrict⟩
            let D₁ : Code n := replaceColumn D t s'
            have hlin₁ : IsLinear D₁ := isLinear_replace_0 D hlin t ht s' hs'
            have hcount₁ : count D₁ 0 = 0 := by
              rw [count_replace_0_nonzero D t s' ht (col0_ne_of_colVal_356 hs')]
              omega
            exact ⟨D₁, hlin₁, hcount₁, universalBetter_of_strict hstrict, Or.inl hstrict⟩
        · -- count D 0 ≥ 2
          rcases two_zero_columns D (by omega : 2 ≤ count D 0) with ⟨t₁, t₂, htne, ht1, ht2, s₁, s₂, hs1, hs2, hstrict⟩
          let D₁ : Code n := replaceColumn (replaceColumn D t₁ s₁) t₂ s₂
          have hlin₁ : IsLinear D₁ := by
            have hlin₁' : IsLinear (replaceColumn D t₁ s₁) :=
              isLinear_replace_0 D hlin t₁ ht1 s₁ hs1
            have ht2' : (replaceColumn D t₁ s₁) t₂ = col0 := by
              have hne : t₂ ≠ t₁ := htne.symm
              simp [replaceColumn, hne, ht2]
            exact isLinear_replace_0 (replaceColumn D t₁ s₁) hlin₁' t₂ ht2' s₂ hs2
          have hcount₁ : count D₁ 0 = count D 0 - 2 := by
            have hc2 : count (replaceColumn (replaceColumn D t₁ s₁) t₂ s₂) 0 =
                count (replaceColumn D t₁ s₁) 0 - 1 :=
              count_replace_0_nonzero (replaceColumn D t₁ s₁) t₂ s₂
                (by have hne : t₂ ≠ t₁ := htne.symm
                    simp [replaceColumn, hne, ht2])
                (col0_ne_of_colVal_356 hs2)
            have hc1 : count (replaceColumn D t₁ s₁) 0 = count D 0 - 1 :=
              count_replace_0_nonzero D t₁ s₁ ht1 (col0_ne_of_colVal_356 hs1)
            rw [hc2, hc1]
            omega
          by_cases h₁z : count D₁ 0 = 0
          · exact ⟨D₁, hlin₁, h₁z, universalBetter_of_strict hstrict, Or.inl hstrict⟩
          · have hlt : count D₁ 0 < count D 0 := by omega
            have h₁pos : 1 ≤ count D₁ 0 := by omega
            have hlt' : count D₁ 0 < c := by omega
            have hrec := ih (count D₁ 0) hlt' D₁ hlin₁ rfl h₁pos
            rcases hrec with ⟨D', hlin', hz', hbetter, hflag⟩
            have hflag' : UniversalStrictBetter D' D ∨
                (Odd (count D' 3) ∧ Odd (count D' 5) ∧ Odd (count D' 6)) := by
              rcases hflag with hflag1 | hflag2
              · exact Or.inl (universalStrictBetter_trans hflag1 hstrict)
              · exact Or.inr hflag2
            exact ⟨D', hlin', hz', universalBetter_trans hbetter (universalBetter_of_strict hstrict), hflag'⟩
  exact hmain (count D 0) D hlin rfl hz
end N4Code
