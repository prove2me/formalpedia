-- Prove2me | solution 1 for BN.det_mul_eq_sum_strictMono_width3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:07:03.155235+00:00
-- url     : https://prove2.me/submissions/e5c27097-f2d0-488d-94ff-08015c3fbe52

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_e9.hex_37.Thm_BN_det_mul_eq_zero_of_three_lt
import Theorems.hex_f3.hex_51.Thm_BN_isEmpty_strictMonoFin3_of_three_lt
import Theorems.hex_77.hex_aa.Thm_BN_strictMono_eq_id
import Theorems.hex_40.hex_e0.Thm_BN_succAboveStrictMono_bijective
import Theorems.hex_80.hex_79.Thm_BN_constStrictMono_bijective
import Theorems.hex_bb.hex_bf.Thm_BN_det_mul_width3_two

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {r : ℕ}
    (P : Matrix (Fin r) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin r) ℝ) :
    (P * Q).det =
      ∑ S : StrictMonoFin3 r, (P.submatrix id S.1).det * (Q.submatrix S.1 id).det := by
  match r with
  | 0 =>
    haveI : Unique (StrictMonoFin3 0) :=
      { default := ⟨isEmptyElim, Subsingleton.strictMono _⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
    rw [Fintype.sum_unique, det_fin_zero, det_fin_zero, det_fin_zero, mul_one]
  | 1 =>
    rw [← constStrictMono_bijective.sum_comp fun S ↦
      (P.submatrix id S.1).det * (Q.submatrix S.1 id).det]
    simp [constStrictMono, mul_apply, submatrix_apply, Fin.sum_univ_three]
  | 2 =>
    rw [← succAboveStrictMono_bijective.sum_comp fun S ↦
      (P.submatrix id S.1).det * (Q.submatrix S.1 id).det]
    simpa [succAboveStrictMono, Fin.sum_univ_three] using det_mul_width3_two P Q
  | 3 =>
    haveI : Subsingleton (StrictMonoFin3 3) :=
      ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ Subtype.ext ((strictMono_eq_id hf).trans (strictMono_eq_id hg).symm)⟩
    rw [Fintype.sum_subsingleton _ ⟨id, strictMono_id⟩]
    simp [det_mul]
  | r + 4 =>
    have hr : 3 < r + 4 := by omega
    haveI := isEmpty_strictMonoFin3_of_three_lt hr
    rw [det_mul_eq_zero_of_three_lt hr, Fintype.sum_empty]
end BN
