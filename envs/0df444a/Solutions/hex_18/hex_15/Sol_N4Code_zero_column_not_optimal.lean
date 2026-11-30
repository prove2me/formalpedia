-- Prove2me | solution 1 for N4Code.zero_column_not_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:46:45.20074+00:00
-- url     : https://prove2.me/submissions/f81e5a0b-aede-4a52-abd5-b532fec34144

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_b8.hex_28.Thm_N4Code_weight04Count_equiv
import Theorems.hex_02.hex_cf.Thm_N4Code_weight04Count_c0form
import Theorems.hex_0d.hex_4b.Thm_N4Code_c0form_replaced_not_equiv_c0form
import Theorems.hex_b6.hex_44.Thm_N4Code_linear_c0form_not_optimal
import Theorems.hex_9c.hex_df.Thm_N4Code_noStrict_of_equal
import Theorems.hex_14.hex_ae.Thm_N4Code_C0form_types
import Theorems.hex_f0.hex_5d.Thm_N4Code_colVal_eq_zero_iff_col0
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_e5.hex_af.Thm_N4Code_linCode_eq_of_counts
import Theorems.hex_5f.hex_89.Thm_N4Code_linear_equiv_linearCode
import Theorems.hex_fe.hex_18.Thm_N4Code_noStrict_of_equiv
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_6c.hex_14.Thm_N4Code_zero_column
import Theorems.hex_77.hex_8d.Thm_N4Code_zero_column_strict


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : 3 < n) {C : Code n}
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False)
    (t : Fin n) (ht : C t = col0) : False := by
  have h0pos : 1 ≤ count C 0 := count_pos_of_colVal C t (by rw [ht]; decide)
  by_cases hC0 : ∃ C0, Equivalent C C0 ∧ C0form C0
  · rcases hC0 with ⟨C0, hEq, hC0f⟩
    have hnoStrictC0 : ∀ D : Code n, UniversalStrictBetter D C0 → False :=
      noStrict_of_equiv hnoStrict hEq
    have h0posC0 : 1 ≤ count C0 0 := by
      have hwC : 1 ≤ weight04Count C := by
        unfold weight04Count
        have hmem : t ∈ (Finset.univ.filter fun u : Fin n => colWeight (C u) = 0 ∨ colWeight (C u) = 4) := by
          exact Finset.mem_filter.mpr ⟨by simp, Or.inl (by rw [ht]; decide)⟩
        exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨t, hmem⟩)
      have hw0 : count C0 0 = weight04Count C :=
        ((weight04Count_equiv hEq).trans (weight04Count_c0form C0 hC0f)).symm
      rw [hw0]
      exact hwC
    rcases exists_col_of_colVal C0 0 h0posC0 with ⟨t0, ht0⟩
    have ht0' : C0 t0 = col0 := (colVal_eq_zero_iff_col0 (C0 t0)).mp ht0
    let L1 : Code n := replaceColumn C0 t0 col3
    have hEqL1 : UniversalEqual L1 C0 :=
      (zero_column C0 t0 ht0' ⟨C0, equivalent_refl C0, hC0f⟩ col3)
    have hnoStrictL1 : ∀ D : Code n, UniversalStrictBetter D L1 → False :=
      noStrict_of_equal hEqL1 hnoStrictC0
    by_cases h1 : count C0 0 = 1
    · have hc0L1 : count L1 0 = 0 := by
        have hc := count_replace_dec C0 t0 col3 0 (by rw [ht0']; decide) (by decide)
        rw [hc, h1]
      have hc3 : count L1 3 = 1 := by
        have hc := count_replace_inc C0 t0 col3 3 (by rw [ht0']; decide) (by decide)
        rw [hc]
        have h3z : count C0 3 = 0 := by
          rw [count_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have hcv : colVal (C0 u) = 3 := (Finset.mem_filter.mp hu).2
          rcases C0form_types C0 hC0f u with h0 | h5 | h6
          · rw [h0] at hcv; norm_num at hcv
          · rw [h5] at hcv; norm_num at hcv
          · rw [h6] at hcv; norm_num at hcv
        omega
      have hc5 : count L1 5 = count C0 5 :=
        count_replace_eq C0 t0 col3 5 (by rw [ht0']; decide) (by decide)
      have hc6 : count L1 6 = count C0 6 :=
        count_replace_eq C0 t0 col3 6 (by rw [ht0']; decide) (by decide)
      have hlinL1 : IsLinear L1 := by
        constructor
        · intro u
          by_cases hu : u = t0
          · subst u
            have hcu : L1 t0 = col3 := by simp [L1, replaceColumn]
            rw [hcu]
            right; left; decide
          · have hcu : L1 u = C0 u := by simp [L1, replaceColumn, hu]
            rcases C0form_types C0 hC0f u with h0 | h5 | h6
            · left; rw [hcu, h0]
            · right; right; left; rw [hcu, h5]
            · right; right; right; rw [hcu, h6]
        · left; constructor
          · rw [hc3]; norm_num
          · have h5 : 1 ≤ count C0 5 := by rcases hC0f.2.1 with ⟨m, hm⟩; omega
            rw [hc5]
            omega
      have hodd : Odd n := by
        have hcnt : count C0 0 + count C0 5 + count C0 6 = n := hC0f.1
        rcases hC0f.2.1 with ⟨a, ha⟩
        rcases hC0f.2.2 with ⟨b, hb⟩
        refine ⟨a + b + 1, ?_⟩
        omega
      have hsum : 1 + count C0 5 + count C0 6 = n := by
        have hcnt : count C0 0 + count C0 5 + count C0 6 = n := hC0f.1
        omega
      have hsumL : 1 + count L1 5 + count L1 6 = n := by
        rw [← hc3, linear_count_sum_eq L1 hlinL1 hc0L1]
      rcases linear_c0form_not_optimal hn hodd hsumL
        (by simpa [hc5] using hC0f.2.1) (by simpa [hc6] using hC0f.2.2) with ⟨O, hlinO, hdom⟩
      have hEqLin := linear_equiv_linearCode L1 hlinL1 hc0L1
      have hEqCodes : linCode (count L1 3) (count L1 5) (count L1 6) (linear_count_sum_eq L1 hlinL1 hc0L1) =
          linCode 1 (count L1 5) (count L1 6) hsumL :=
        linCode_eq_of_counts hc3 rfl rfl (linear_count_sum_eq L1 hlinL1 hc0L1) hsumL
      have hdom' : UniversalStrictBetter O
          (linCode (count L1 3) (count L1 5) (count L1 6) (linear_count_sum_eq L1 hlinL1 hc0L1)) := by
        rw [hEqCodes]
        exact hdom
      have hdomL : UniversalStrictBetter O L1 := by
        have hU : UniversalEqual
            (linCode (count L1 3) (count L1 5) (count L1 6) (linear_count_sum_eq L1 hlinL1 hc0L1)) L1 :=
          universalEqual_of_equivalent L1
            (linCode (count L1 3) (count L1 5) (count L1 6) (linear_count_sum_eq L1 hlinL1 hc0L1)) hEqLin
        exact universalStrictBetter_of_eq_left hdom' hU
      exact hnoStrictL1 O hdomL
    · have h2 : 2 ≤ count C0 0 := by omega
      have hnotC0L1 : ¬ ∃ C0', Equivalent L1 C0' ∧ C0form C0' :=
        c0form_replaced_not_equiv_c0form C0 hC0f t0 ht0' h2
      have h0posL1 : 1 ≤ count L1 0 := by
        have hc := count_replace_dec C0 t0 col3 0 (by rw [ht0']; decide) (by decide)
        rw [hc]
        omega
      rcases zero_column_strict L1 h0posL1 hnotC0L1 with ⟨t', ht', s', hs', hstrict⟩
      exact hnoStrictL1 (replaceColumn L1 t' s') hstrict
  · rcases zero_column_strict C h0pos hC0 with ⟨t', ht', s', hs', hstrict⟩
    exact hnoStrict (replaceColumn C t' s') hstrict
end N4Code
