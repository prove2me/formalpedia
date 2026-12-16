-- Prove2me | solution 1 for Gabric2026.join_counts
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:04:44.987502+00:00
-- url     : https://prove2.me/submissions/cf164511-7e98-4e38-b739-e3cb7e7fcab1

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem subL_count0 (x : List (Fin 2)) : (subL x).count 0 = x.length := by
  induction x with
  | nil => simp [subL]
  | cons a x ih =>
    simp only [subL, List.flatMap_cons] at ih ⊢
    fin_cases a <;> simp [ih]

theorem subL_count1 (x : List (Fin 2)) : (subL x).count 1 = x.count 1 := by
  induction x with
  | nil => simp [subL]
  | cons a x ih =>
    simp only [subL, List.flatMap_cons] at ih ⊢
    fin_cases a <;> simp [ih]

theorem subL_length (x : List (Fin 2)) : (subL x).length = x.length + x.count 1 := by
  induction x with
  | nil => simp [subL]
  | cons a x ih =>
    simp only [subL, List.flatMap_cons] at ih ⊢
    fin_cases a <;> simp [ih] <;> omega

theorem subH_count0 (y : List (Fin 2)) : (subH y).count 0 = y.count 0 := by
  induction y with
  | nil => simp [subH]
  | cons a y ih =>
    simp only [subH, List.flatMap_cons] at ih ⊢
    fin_cases a <;> simp [ih]

theorem subH_count1 (y : List (Fin 2)) : (subH y).count 1 = y.length := by
  induction y with
  | nil => simp [subH]
  | cons a y ih =>
    simp only [subH, List.flatMap_cons] at ih ⊢
    fin_cases a <;> simp [ih]

theorem join_counts_arch (x y : List (Fin 2)) :
    (join x y).count 0 = x.length + y.count 0 ∧ (join x y).count 1 = x.count 1 + y.length ∧
    (subL x).length = x.length + x.count 1 := by
  refine ⟨?_, ?_, subL_length x⟩
  · rw [join, List.count_append, subL_count0, subH_count0]
  · rw [join, List.count_append, subL_count1, subH_count1]

end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution (x y : List (Fin 2)) :
    (join x y).count 0 = x.length + y.count 0 ∧ (join x y).count 1 = x.count 1 + y.length ∧
    (subL x).length = x.length + x.count 1 := by
  apply Gabric2026.join_counts_arch <;> assumption
