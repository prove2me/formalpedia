-- Prove2me | solution 1 for N4Code.n3_c0form_equiv_CA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:33.259925+00:00
-- url     : https://prove2.me/submissions/92d38fe0-4823-41a3-80e0-12a1330e353c

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_1c.hex_be.Thm_N4Code_n3_c0form_counts
import Theorems.hex_94.hex_5e.Thm_N4Code_n3_c0form_types
import Theorems.hex_87.hex_19.Thm_N4Code_col_of_count_one
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_f0.hex_5d.Thm_N4Code_colVal_eq_zero_iff_col0
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C0 : Code 3) (h : C0form C0) : Equivalent C0 CA := by
  rcases n3_c0form_counts h with ⟨h0, h5, h6⟩
  have h5pos : 1 ≤ count C0 5 := by rw [h5]
  have h6pos : 1 ≤ count C0 6 := by rw [h6]
  rcases exists_col_of_colVal C0 0 (by rw [h0]) with ⟨t0, ht0⟩
  rcases exists_col_of_colVal C0 5 h5pos with ⟨t5, ht5⟩
  rcases exists_col_of_colVal C0 6 h6pos with ⟨t6, ht6⟩
  have hc0 : C0 t0 = col0 := (colVal_eq_zero_iff_col0 (C0 t0)).mp ht0
  have hc5 : C0 t5 = col5 := (colVal_eq_five_iff_col5 (C0 t5)).mp ht5
  have hc6 : C0 t6 = col6 := (colVal_eq_six_iff_col6 (C0 t6)).mp ht6
  have huniq0 : ∀ u : Fin 3, C0 u = col0 → u = t0 := col_of_count_one (C := C0) t0 hc0 h0
  have huniq5 : ∀ u : Fin 3, C0 u = col5 → u = t5 := by
    intro u hu
    by_contra hne
    have hcv : colVal (C0 u) = 5 := by rw [hu]; decide
    have hu' : u ∈ (Finset.univ.filter fun v : Fin 3 => colVal (C0 v) = 5) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ u, hcv⟩
    have ht5' : t5 ∈ (Finset.univ.filter fun v : Fin 3 => colVal (C0 v) = 5) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ t5, ht5⟩
    have hsub : ({u, t5} : Finset (Fin 3)) ⊆
        (Finset.univ.filter fun v : Fin 3 => colVal (C0 v) = 5) := by
      intro v hv
      simp at hv
      rcases hv with hv | hv
      · subst v; exact hu'
      · subst v; exact ht5'
    have hcard2 : 2 ≤ ({u, t5} : Finset (Fin 3)).card := by
      rw [Finset.card_insert_of_notMem]
      · simp
      · intro hmem; exact hne (by simpa using hmem)
    have hc : 2 ≤ count C0 5 := by
      simpa [count_eq_card] using le_trans hcard2 (Finset.card_le_card hsub)
    omega
  have huniq6 : ∀ u : Fin 3, C0 u = col6 → u = t6 := by
    intro u hu
    by_contra hne
    have hcv : colVal (C0 u) = 6 := by rw [hu]; decide
    have hu' : u ∈ (Finset.univ.filter fun v : Fin 3 => colVal (C0 v) = 6) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ u, hcv⟩
    have ht6' : t6 ∈ (Finset.univ.filter fun v : Fin 3 => colVal (C0 v) = 6) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ t6, ht6⟩
    have hsub : ({u, t6} : Finset (Fin 3)) ⊆
        (Finset.univ.filter fun v : Fin 3 => colVal (C0 v) = 6) := by
      intro v hv
      simp at hv
      rcases hv with hv | hv
      · subst v; exact hu'
      · subst v; exact ht6'
    have hcard2 : 2 ≤ ({u, t6} : Finset (Fin 3)).card := by
      rw [Finset.card_insert_of_notMem]
      · simp
      · intro hmem; exact hne (by simpa using hmem)
    have hc : 2 ≤ count C0 6 := by
      simpa [count_eq_card] using le_trans hcard2 (Finset.card_le_card hsub)
    omega
  have htri : ∀ t : Fin 3, t = t0 ∨ t = t5 ∨ t = t6 := by
    intro t
    rcases n3_c0form_types h t with hv0 | hv5 | hv6
    · left; exact huniq0 t ((colVal_eq_zero_iff_col0 (C0 t)).mp hv0)
    · right; left; exact huniq5 t ((colVal_eq_five_iff_col5 (C0 t)).mp hv5)
    · right; right; exact huniq6 t ((colVal_eq_six_iff_col6 (C0 t)).mp hv6)
  have htne05 : t0 ≠ t5 := by
    intro heq
    have hv : colVal (C0 t0) = 5 := by rw [heq]; exact ht5
    norm_num [ht0] at hv
  have htne06 : t0 ≠ t6 := by
    intro heq
    have hv : colVal (C0 t0) = 6 := by rw [heq]; exact ht6
    norm_num [ht0] at hv
  have htne56 : t5 ≠ t6 := by
    intro heq
    have hv : colVal (C0 t5) = 6 := by rw [heq]; exact ht6
    norm_num [ht5] at hv
  let posOf : ℕ → Fin 3 := fun i => if i = 0 then ⟨2, by decide⟩ else if i = 5 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let toFun : Fin 3 → Fin 3 := fun t => posOf (colVal (C0 t))
  let invFun : Fin 3 → Fin 3 := fun j => if j.val = 2 then t0 else if j.val = 1 then t5 else t6
  let p : Fin 3 ≃ Fin 3 :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro t
        rcases htri t with ht0c | ht5c | ht6c
        · subst t; simp [toFun, invFun, posOf, ht0]
        · subst t; simp [toFun, invFun, posOf, ht5]
        · subst t; simp [toFun, invFun, posOf, ht6]
      right_inv := by
        intro j
        fin_cases j
        · simp [toFun, invFun, posOf, ht6]
        · simp [toFun, invFun, posOf, ht5]
        · simp [toFun, invFun, posOf, ht0] }
  refine ⟨Equiv.swap (1 : Fin 4) (3 : Fin 4), p, fun _ => false, ?_⟩
  intro t
  rcases htri t with ht0c | ht5c | ht6c
  · subst t
    have hp : p t0 = ⟨2, by decide⟩ := by simp [p, toFun, posOf, ht0]
    simp [CA, hp, hc0]
    decide
  · subst t
    have hp : p t5 = ⟨1, by decide⟩ := by simp [p, toFun, posOf, ht5]
    simp [CA, hp, hc5]
    decide
  · subst t
    have hp : p t6 = ⟨0, by decide⟩ := by simp [p, toFun, posOf, ht6]
    simp [CA, hp, hc6]
    decide
end N4Code
