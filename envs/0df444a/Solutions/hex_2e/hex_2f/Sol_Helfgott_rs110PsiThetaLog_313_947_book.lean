-- Prove2me | solution 1 for Helfgott.rs110PsiThetaLog_313_947_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T11:48:49.296754+00:00
-- url     : https://prove2.me/submissions/647de5e9-54d2-4efb-aaa0-cd182dcc0131

import Mathlib
import Theorems.hex_88.hex_f9.Thm_Helfgott_finiteRH1894438_of_RH_book
import Theorems.hex_5a.hex_75.Thm_Helfgott_rs110PsiTL_22_23_book
import Theorems.hex_7a.hex_23.Thm_Helfgott_rs110PsiTL_23_313_book
import Theorems.hex_98.hex_11.Thm_Helfgott_rs110PsiTL_313_457_book
import Theorems.hex_6e.hex_49.Thm_Helfgott_rs110PsiTL_457_548_book
import Theorems.hex_60.hex_a8.Thm_Helfgott_rs110PsiTL_548_614_book
import Theorems.hex_da.hex_12.Thm_Helfgott_rs110PsiTL_614_668_book
import Theorems.hex_64.hex_5f.Thm_Helfgott_rs110PsiTL_668_714_book
import Theorems.hex_04.hex_d6.Thm_Helfgott_rs110PsiTL_714_758_book
import Theorems.hex_16.hex_2a.Thm_Helfgott_rs110PsiTL_758_800_book
import Theorems.hex_b3.hex_d1.Thm_Helfgott_rs110PsiTL_800_844_book
import Theorems.hex_ef.hex_bf.Thm_Helfgott_rs110PsiTL_844_892_book
import Theorems.hex_0b.hex_c1.Thm_Helfgott_rs110PsiTL_892_920_book
import Theorems.hex_a3.hex_67.Thm_Helfgott_rs110PsiTL_920_947_book
import Theorems.hex_65.hex_9f.Thm_Helfgott_rs110PsiTL_947_1300_book
import Theorems.hex_82.hex_eb.Thm_Helfgott_rs110PsiTL_ge1300_book

import Mathlib

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 313 ≤ x → x ≤ Real.exp 947 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx hxend
  rcases le_or_gt x (Real.exp 457) with h1 | h1
  · exact Helfgott.rs110PsiTL_313_457_book hRH x hx h1
  · rcases le_or_gt x (Real.exp 548) with h2 | h2
    · exact Helfgott.rs110PsiTL_457_548_book hRH x h1.le h2
    · rcases le_or_gt x (Real.exp 614) with h3 | h3
      · exact Helfgott.rs110PsiTL_548_614_book hRH x h2.le h3
      · rcases le_or_gt x (Real.exp 668) with h4 | h4
        · exact Helfgott.rs110PsiTL_614_668_book hRH x h3.le h4
        · rcases le_or_gt x (Real.exp 714) with h5 | h5
          · exact Helfgott.rs110PsiTL_668_714_book hRH x h4.le h5
          · rcases le_or_gt x (Real.exp 758) with h6 | h6
            · exact Helfgott.rs110PsiTL_714_758_book hRH x h5.le h6
            · rcases le_or_gt x (Real.exp 800) with h7 | h7
              · exact Helfgott.rs110PsiTL_758_800_book hRH x h6.le h7
              · rcases le_or_gt x (Real.exp 844) with h8 | h8
                · exact Helfgott.rs110PsiTL_800_844_book hRH x h7.le h8
                · rcases le_or_gt x (Real.exp 892) with h9 | h9
                  · exact Helfgott.rs110PsiTL_844_892_book hRH x h8.le h9
                  · rcases le_or_gt x (Real.exp 920) with h10 | h10
                    · exact Helfgott.rs110PsiTL_892_920_book hRH x h9.le h10
                    · exact Helfgott.rs110PsiTL_920_947_book hRH x h10.le hxend
