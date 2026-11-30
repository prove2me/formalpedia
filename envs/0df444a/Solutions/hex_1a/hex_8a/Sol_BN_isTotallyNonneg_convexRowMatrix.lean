-- Prove2me | solution 1 for BN.isTotallyNonneg_convexRowMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:25:07.680048+00:00
-- url     : https://prove2.me/submissions/b04a5010-23fc-48c8-8015-8113b19bbdd4

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_b6.hex_f2.Thm_BN_row3_nonneg
import Theorems.hex_05.hex_ac.Thm_BN_det_convexRowMatrix_two
import Theorems.hex_c1.hex_3b.Thm_BN_det_convexRowMatrix_three
import Theorems.hex_f3.hex_51.Thm_BN_isEmpty_strictMonoFin3_of_three_lt
import Theorems.hex_77.hex_aa.Thm_BN_strictMono_eq_id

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
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) {k : ℕ} {t : Fin k → ℝ}
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) :
    IsTotallyNonneg (convexRowMatrix f t) := by
  intro r I J hI hJ
  match r with
  | 0 =>
    rw [det_fin_zero]
    exact zero_le_one
  | 1 =>
    rw [det_fin_one]
    simpa [convexRowMatrix, submatrix_apply] using row3_nonneg hfnn (htpos (I 0)) (J 0)
  | 2 =>
    have hI01 : I 0 < I 1 := hI (by decide : (0 : Fin 2) < 1)
    have htu : t (I 0) ≤ t (I 1) := htmono hI01.le
    have hmat : (convexRowMatrix f t).submatrix I J =
        row3Pair (f := f) (t (I 0)) (t (I 1)) J := by
      ext i j
      fin_cases i <;> simp [convexRowMatrix, row3Pair, submatrix_apply]
    rw [hmat]
    exact det_convexRowMatrix_two hf hf0 hfnn (htpos (I 0)) htu hJ
  | 3 =>
    have hJid : J = id := strictMono_eq_id hJ
    have h01 : I 0 < I 1 := hI (by decide : (0 : Fin 3) < 1)
    have h12 : I 1 < I 2 := hI (by decide : (1 : Fin 3) < 2)
    have htu : t (I 0) ≤ t (I 1) := htmono h01.le
    have huv : t (I 1) ≤ t (I 2) := htmono h12.le
    have hmat :
        (convexRowMatrix f t).submatrix I J =
          row3Triple (f := f) (t (I 0)) (t (I 1)) (t (I 2)) := by
      subst hJid
      ext i j
      fin_cases i <;> simp [convexRowMatrix, row3Triple, submatrix_apply]
    rw [hmat]
    exact det_convexRowMatrix_three hf (htpos (I 0)) htu huv
  | r + 4 =>
    exact (isEmpty_strictMonoFin3_of_three_lt (by omega)).elim ⟨J, hJ⟩
end BN
