-- Prove2me | solution 1 for MixedTomoReduction.proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:01.277371+00:00
-- url     : https://prove2.me/submissions/7d83ca1c-060e-40ca-9b4d-04f4e41c693a

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal MixedTomoReduction
open scoped Matrix ComplexConjugate ComplexOrder

theorem solution (d r : ℕ) (M : Op (Fin d × Fin r)) :
    let swapAC : Op (Fin d × Fin r × Fin d) :=
      fun x y => if x = (y.2.2, y.2.1, y.1) then 1 else 0
    let MI : Op (Fin d × Fin r × Fin d) :=
      fun x y => M (x.1, x.2.1) (y.1, y.2.1) * if x.2.2 = y.2.2 then 1 else 0
    let trA : Op (Fin d × Fin r × Fin d) → Op (Fin r × Fin d) :=
      fun X u v => ∑ i : Fin d, X (i, u) (i, v)
    let M_CB : Op (Fin r × Fin d) := fun u v => M (u.2, u.1) (v.2, v.1)
    trA (swapAC * MI) = M_CB ∧ trA (MI * swapAC) = M_CB := by
  intro swapAC MI trA M_CB
  have swap_row (x y : Fin d × Fin r × Fin d) :
      swapAC x y = if y = (x.2.2, x.2.1, x.1) then 1 else 0 := by
    have h : x = (y.2.2, y.2.1, y.1) ↔ y = (x.2.2, x.2.1, x.1) := by
      constructor <;> intro e <;> rw [e]
    simp only [swapAC, h]
  constructor
  · apply Matrix.ext
    intro u v
    simp only [trA, Matrix.mul_apply, swap_row, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
    simp [MI, M_CB, mul_ite]
  · apply Matrix.ext
    intro u v
    simp only [trA, Matrix.mul_apply]
    simp only [swapAC, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
    simp [MI, M_CB, mul_ite]
