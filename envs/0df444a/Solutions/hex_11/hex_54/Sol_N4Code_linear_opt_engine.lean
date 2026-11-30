-- Prove2me | solution 1 for N4Code.linear_opt_engine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:49.051272+00:00
-- url     : https://prove2.me/submissions/ad28b2e1-7e5b-4ee4-844b-72f712d87d2b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left
import Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
import Theorems.hex_bc.hex_fc.Thm_N4Code_universalStrictBetter_of_eq_right
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_a1.hex_1f.Thm_N4Code_universalStrictBetter_trans
import Theorems.hex_dd.hex_90.Thm_N4Code_linear_descent_step_ge4
import Theorems.hex_33.hex_a8.Thm_N4Code_linCode_sorted_equiv
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (I1 I2 : Code n)
    (hEqI : UniversalEqual I1 I2)
    (rbase : ∀ A B C : ℕ, ∀ hsumABC : A + B + C = n, C ≤ B → B ≤ A → A - C ≤ 3 →
        ¬ Equivalent I1 (linCode A B C hsumABC) → ¬ Equivalent I2 (linCode A B C hsumABC) →
          UniversalStrictBetter I1 (linCode A B C hsumABC) ∧
          UniversalStrictBetter I2 (linCode A B C hsumABC)) :
    ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      ¬ Equivalent I1 (linCode a b c hsum) → ¬ Equivalent I2 (linCode a b c hsum) →
        UniversalStrictBetter I1 (linCode a b c hsum) ∧
        UniversalStrictBetter I2 (linCode a b c hsum) := by
  have hmain : ∀ s : ℕ, ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      max a (max b c) - min a (min b c) = s →
        ¬ Equivalent I1 (linCode a b c hsum) →
        ¬ Equivalent I2 (linCode a b c hsum) →
          UniversalStrictBetter I1 (linCode a b c hsum) ∧
          UniversalStrictBetter I2 (linCode a b c hsum) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b c hsum hspread hne1 hne2
      rcases linCode_sorted_equiv hsum with ⟨A, B, C, hsumABC, hord, hEqABC, hEq, hspEq⟩
      have hspABC : max A (max B C) - min A (min B C) = s := by
        rw [hspEq]
        exact hspread
      have hAC : A - C = s := by
        have hCA : C ≤ A := by omega
        have hred : max A (max B C) - min A (min B C) = A - C := by
          simp [hord, hEqABC, hCA]
        rw [← hred]
        exact hspABC
      have hne1S : ¬ Equivalent I1 (linCode A B C hsumABC) := by
        intro hc
        exact hne1 (equivalent_trans hc (equivalent_symm hEq))
      have hne2S : ¬ Equivalent I2 (linCode A B C hsumABC) := by
        intro hc
        exact hne2 (equivalent_trans hc (equivalent_symm hEq))
      by_cases hbase : A - C ≤ 3
      · -- base: the terminal triples
        have hb := rbase A B C hsumABC hord hEqABC hbase hne1S hne2S
        have htr : ∀ J : Code n, UniversalStrictBetter J (linCode A B C hsumABC) →
            UniversalStrictBetter J (linCode a b c hsum) := by
          intro J hJ
          exact universalStrictBetter_of_eq_left hJ
            (universalEqual_of_equivalent (linCode a b c hsum) (linCode A B C hsumABC) hEq)
        exact ⟨htr I1 hb.1, htr I2 hb.2⟩
      · -- descent: strictly better code with smaller spread
        have hsp4 : 4 ≤ A - C := by omega
        rcases linear_descent_step_ge4 ⟨hord, hEqABC⟩ hsumABC hsp4 with ⟨a', c', hsum', hspdec, hbetter⟩
        have hsp' : max a' (max B c') - min a' (min B c') < s := by omega
        have hIH := ih (max a' (max B c') - min a' (min B c')) hsp' a' B c' hsum' rfl
        have hIgtDs1 : UniversalStrictBetter I1 (linCode A B C hsumABC) := by
          by_cases hEq1' : Equivalent I1 (linCode a' B c' hsum')
          · exact universalStrictBetter_of_equiv_left (equivalent_symm hEq1') hbetter
          · by_cases hEq2' : Equivalent I2 (linCode a' B c' hsum')
            · have hI2gt : UniversalStrictBetter I2 (linCode A B C hsumABC) :=
                universalStrictBetter_of_equiv_left (equivalent_symm hEq2') hbetter
              exact universalStrictBetter_of_eq_right hEqI hI2gt
            · rcases hIH hEq1' hEq2' with ⟨h1, h2⟩
              exact universalStrictBetter_trans h1 hbetter
        have hIgtDs2 : UniversalStrictBetter I2 (linCode A B C hsumABC) := by
          by_cases hEq2' : Equivalent I2 (linCode a' B c' hsum')
          · exact universalStrictBetter_of_equiv_left (equivalent_symm hEq2') hbetter
          · by_cases hEq1' : Equivalent I1 (linCode a' B c' hsum')
            · have hI1gt : UniversalStrictBetter I1 (linCode A B C hsumABC) :=
                universalStrictBetter_of_equiv_left (equivalent_symm hEq1') hbetter
              exact universalStrictBetter_of_eq_right (universalEqual_symm hEqI) hI1gt
            · rcases hIH hEq1' hEq2' with ⟨h1, h2⟩
              exact universalStrictBetter_trans h2 hbetter
        have htr : ∀ J : Code n, UniversalStrictBetter J (linCode A B C hsumABC) →
            UniversalStrictBetter J (linCode a b c hsum) := by
          intro J hJ
          exact universalStrictBetter_of_eq_left hJ
            (universalEqual_of_equivalent (linCode a b c hsum) (linCode A B C hsumABC) hEq)
        exact ⟨htr I1 hIgtDs1, htr I2 hIgtDs2⟩
  intro a b c hsum hne1 hne2
  have hm := hmain (max a (max b c) - min a (min b c)) a b c hsum rfl hne1 hne2
  exact hm
end N4Code
