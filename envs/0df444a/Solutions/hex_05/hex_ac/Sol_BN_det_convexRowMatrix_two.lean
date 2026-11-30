-- Prove2me | solution 1 for BN.det_convexRowMatrix_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:16:11.982468+00:00
-- url     : https://prove2.me/submissions/dcb12e4e-81d6-4b9f-ac7a-ec460809b9fc

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_5c.hex_82.Thm_BN_row3_one_two_minors_nonneg
import Theorems.hex_4d.hex_61.Thm_BN_exists_eq_succAbove_of_strictMono

attribute [local simp] BN.row3_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two

set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}
namespace BN
theorem _root_.solution
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0)
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) {J : Fin 2 → Fin 3}
    (hJ : StrictMono J) :
    0 ≤ (row3Pair (f := f) t u J).det := by
  obtain ⟨s, hs⟩ := exists_eq_succAbove_of_strictMono hJ
  subst hs
  have hminors := row3_one_two_minors_nonneg hf hf0 hfnn ht htu
  fin_cases s
  · rw [det_fin_two]
    simp [row3Pair, of_apply, row3_one, row3_two]
    linarith [hminors.2.2.2]
  · have h0 : Fin.succAbove (1 : Fin 3) (0 : Fin 2) = 0 := by decide
    have h1 : Fin.succAbove (1 : Fin 3) (1 : Fin 2) = 2 := by decide
    rw [det_fin_two]
    simp [row3Pair, of_apply, h0, h1, row3_zero, row3_two]
    linarith [hminors.2.2.1]
  · have h0 : Fin.succAbove (2 : Fin 3) (0 : Fin 2) = 0 := by decide
    have h1 : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
    rw [det_fin_two]
    simp [row3Pair, of_apply, h0, h1, row3_zero, row3_one]
    linarith [hminors.2.1]
end BN
