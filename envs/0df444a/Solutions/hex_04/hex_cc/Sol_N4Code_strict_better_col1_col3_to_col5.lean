-- Prove2me | solution 1 for N4Code.strict_better_col1_col3_to_col5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:39.068976+00:00
-- url     : https://prove2.me/submissions/f1eb5abf-a271-4cbf-ab5b-bfa90c62080e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_93.hex_86.Thm_N4Code_exists_ne_fin
import Theorems.hex_7c.hex_6b.Thm_N4Code_universalStrictBetter_of_rows_subset


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn2 : 2 ≤ n) (C : Code n) (t : Fin n)
    (ht : C t = col1) (hall : ∀ u : Fin n, u ≠ t → C u = col3) :
    ∃ D : Code n, UniversalStrictBetter D C := by
  let D : Code n := replaceColumn C t col5
  have hDt : D t = col5 := by simp [D, replaceColumn]
  have hDall : ∀ u : Fin n, u ≠ t → D u = col3 := by
    intro u hu
    simp [D, replaceColumn, hu, hall u hu]
  have hsup : ∀ j : Fin 4, ∃ j' : Fin 4, row C j = row D j' := by
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      funext u
      by_cases hu : u = t
      · subst u; simp [row, ht, hDt]; decide
      · simp [row, hall u hu, hDall u hu]
    · refine ⟨0, ?_⟩
      funext u
      by_cases hu : u = t
      · subst u; simp [row, ht, hDt]; decide
      · simp [row, hall u hu, hDall u hu]; decide
    · refine ⟨2, ?_⟩
      funext u
      by_cases hu : u = t
      · subst u; simp [row, ht, hDt]; decide
      · simp [row, hall u hu, hDall u hu]
    · refine ⟨3, ?_⟩
      funext u
      by_cases hu : u = t
      · subst u; simp [row, ht, hDt]; decide
      · simp [row, hall u hu, hDall u hu]
  have hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row C j ≠ row D j' := by
    refine ⟨1, ?_⟩
    intro j
    fin_cases j
    · intro h
      have htu := congrFun h t
      simp [row, ht, hDt] at htu
      exact Bool.noConfusion htu
    · intro h
      have htu := congrFun h t
      simp [row, ht, hDt] at htu
      exact Bool.noConfusion htu
    · intro h
      have htu := congrFun h t
      simp [row, ht, hDt] at htu
      exact Bool.noConfusion htu
    · rcases exists_ne_fin hn2 t with ⟨s, hs⟩
      intro h
      have hsu := congrFun h s
      simp [row, hall s hs, hDall s hs] at hsu
      exact Bool.noConfusion hsu
  exact ⟨D, universalStrictBetter_of_rows_subset C D hsup hnew⟩
end N4Code
