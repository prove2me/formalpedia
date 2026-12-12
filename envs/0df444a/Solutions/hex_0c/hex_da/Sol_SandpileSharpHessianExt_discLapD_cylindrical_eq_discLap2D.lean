-- Prove2me | solution 1 for SandpileSharpHessianExt.discLapD_cylindrical_eq_discLap2D
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:33:41.246438+00:00
-- url     : https://prove2.me/submissions/fd705499-b90d-4545-9f1f-99e03db06e32

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem sumFin_eq (n : Nat) (f : Fin n → Int) : sumFin n f = ∑ k, f k := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Fin.sum_univ_castSucc]
    rfl

theorem solution
    {d : Nat} (i j : Fin d) (hij : i ≠ j)
    (f : Int × Int → Int) (x : Fin d → Int) :
    discLapD (cylLift i j f) x = discLap2D f (x i, x j) := by
  simp only [discLapD, neighborSum, cylLift, discLap2D, sumFin_eq]
  have hji : j ≠ i := fun h => hij h.symm
  set C := f (x i, x j) + f (x i, x j) with hC
  have key : ∀ k : Fin d, (f (addBasis x k 1 i, addBasis x k 1 j) + f (addBasis x k (-1) i, addBasis x k (-1) j))
      = C + (if k = i then (f (x i + 1, x j) + f (x i + -1, x j) - C) else 0)
          + (if k = j then (f (x i, x j + 1) + f (x i, x j + -1) - C) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [addBasis, hij, hji]
    · by_cases hkj : k = j
      · subst hkj
        simp [addBasis, hki, Ne.symm hki]
      · simp [addBasis, hki, hkj, Ne.symm hki, Ne.symm hkj, hC]
  rw [Finset.sum_congr rfl (fun k _ => key k)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  have : (2 * (d : Int) * f (x i, x j)) = d * C := by rw [hC]; ring
  rw [this]
  rw [hC]
  ring_nf
