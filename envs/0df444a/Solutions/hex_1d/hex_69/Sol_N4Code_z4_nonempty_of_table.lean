-- Prove2me | solution 1 for N4Code.z4_nonempty_of_table
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:00:32.890887+00:00
-- url     : https://prove2.me/submissions/d1d425b8-8bef-4312-bc37-8ddd089dd59a

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Theorems.hex_bd.hex_da.Thm_N4Code_exists_goodWord_fixed
import Theorems.hex_5c.hex_a3.Thm_N4Code_Z41_of_w
import Theorems.hex_2d.hex_51.Thm_N4Code_tableZ_bounds

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t₁ t₂ : Fin n) (htne : t₁ ≠ t₂)
    (h1 : C t₁ = col1) (h7 : C t₂ = col7) (h07 : Columns07 C)
    (a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (ha1 : 1 ≤ a1) (ha7 : a7 + 1 ≤ count C 7)
    (hb1 : a1 ≤ count C 1) (hb2 : a2 ≤ count C 2) (hb3 : a3 ≤ count C 3)
    (hb4 : a4 ≤ count C 4) (hb5 : a5 ≤ count C 5) (hb6 : a6 ≤ count C 6)
    (hb7 : a7 ≤ count C 7)
    (h1eq : 2 * (a2 + a3) + count C 4 + count C 5 =
        2 * (a4 + a5) + count C 2 + count C 3 + 1)
    (h2ge : count C 2 + count C 3 + count C 6 + count C 7 ≤ 2 * (a2 + a3 + a6 + a7))
    (h3ge : 2 * (a2 + a6) + count C 1 + count C 5 ≥ 2 * (a1 + a5) + count C 2 + count C 6) :
    ∃ y : Word n, Z41 C t₁ t₂ y := by
  let k : ℕ → ℕ := tableZ a1 a2 a3 a4 a5 a6 a7
  have hk1' : 1 ≤ k 1 := by simp [k, tableZ, ha1]
  have hk7' : k 7 + 1 ≤ count C 7 := by simp [k, tableZ, ha7]
  have hkfeas : ∀ i ∈ Finset.Icc 0 15, k i ≤ count C i := by
    apply tableZ_bounds C a1 a2 a3 a4 a5 a6 a7 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have ht1 : colVal (C t₁) = 1 := by rw [h1]; decide
  have ht2 : colVal (C t₂) = 7 := by rw [h7]; decide
  rcases exists_goodWord_fixed C k t₁ t₂ ht1 ht2 hk1' hk7' hkfeas with ⟨y, hy1, hy2, hw⟩
  have hw1 : w_i C 1 y = a1 := by
    have := hw 1 (by simp)
    simpa [k, tableZ] using this
  have hw2 : w_i C 2 y = a2 := by
    have := hw 2 (by simp)
    simpa [k, tableZ] using this
  have hw3 : w_i C 3 y = a3 := by
    have := hw 3 (by simp)
    simpa [k, tableZ] using this
  have hw4 : w_i C 4 y = a4 := by
    have := hw 4 (by simp)
    simpa [k, tableZ] using this
  have hw5 : w_i C 5 y = a5 := by
    have := hw 5 (by simp)
    simpa [k, tableZ] using this
  have hw6 : w_i C 6 y = a6 := by
    have := hw 6 (by simp)
    simpa [k, tableZ] using this
  have hw7 : w_i C 7 y = a7 := by
    have := hw 7 (by simp)
    simpa [k, tableZ] using this
  refine ⟨y, ?_⟩
  apply Z41_of_w C t₁ t₂ htne h1 h7 h07 y hy1 hy2
  · rw [hw2, hw3, hw4, hw5]
    omega
  · rw [hw2, hw3, hw6, hw7]
    omega
  · rw [hw1, hw2, hw5, hw6]
    omega
end N4Code
