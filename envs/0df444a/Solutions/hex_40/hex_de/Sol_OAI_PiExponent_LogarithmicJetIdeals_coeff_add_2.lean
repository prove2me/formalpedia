-- Prove2me | solution 2 for OAI.PiExponent.LogarithmicJetIdeals.coeff_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:18:15.135483+00:00
-- url     : https://prove2.me/submissions/6d0815db-bd67-48a1-bc47-eb5d23c7da07

import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv

open scoped BigOperators
theorem solution {n : Nat}
    (phi : Fin n → MvPowerSeries (Fin n) Complex)
    (Q R : MvPolynomial (Fin n) Complex)
    (e : Fin n → Nat) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm e)
      (MvPolynomial.aeval phi (Q + R)) =
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm e)
      (MvPolynomial.aeval phi Q) +
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm e)
      (MvPolynomial.aeval phi R) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
