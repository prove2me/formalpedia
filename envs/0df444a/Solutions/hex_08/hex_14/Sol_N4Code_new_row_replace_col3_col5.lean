-- Prove2me | solution 1 for N4Code.new_row_replace_col3_col5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:40.025622+00:00
-- url     : https://prove2.me/submissions/467a1c14-9089-4d91-9396-a043b8b111db

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_93.hex_86.Thm_N4Code_exists_ne_fin

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hn : 2 ≤ n)
    (hall : ∀ u, C u = col3) :
    ∀ j : Fin 4, row C j ≠ row (replaceColumn C t col5) 1 := by
  intro j
  fin_cases j
  · intro h
    have hcon := congrFun h t
    change colBit 0 (C t) = colBit 1 (replaceColumn C t col5 t) at hcon
    rw [hall t] at hcon
    simp [replaceColumn, colBit, col3, col5] at hcon
  · intro h
    have hcon := congrFun h t
    change colBit 1 (C t) = colBit 1 (replaceColumn C t col5 t) at hcon
    rw [hall t] at hcon
    simp [replaceColumn, colBit, col3, col5] at hcon
  · rcases exists_ne_fin hn t with ⟨u, hut⟩
    intro h
    have hcon := congrFun h u
    change colBit 2 (C u) = colBit 1 (replaceColumn C t col5 u) at hcon
    rw [hall u] at hcon
    have hcu : replaceColumn C t col5 u = C u := by simp [replaceColumn, hut]
    rw [hcu, hall u] at hcon
    simp [colBit, col3] at hcon
  · rcases exists_ne_fin hn t with ⟨u, hut⟩
    intro h
    have hcon := congrFun h u
    change colBit 3 (C u) = colBit 1 (replaceColumn C t col5 u) at hcon
    rw [hall u] at hcon
    have hcu : replaceColumn C t col5 u = C u := by simp [replaceColumn, hut]
    rw [hcu, hall u] at hcon
    simp [colBit, col3] at hcon
end N4Code
