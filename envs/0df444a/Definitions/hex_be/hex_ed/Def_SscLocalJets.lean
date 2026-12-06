-- Prove2me | Definitions.hex_be.hex_ed.Def_SscLocalJets
-- name    : SscLocalJets
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.033243+00:00
-- url     : https://prove2.me/theorems/beeda650-f99d-5504-8c90-5fe68e7447fe
-- title:
--   Integral local interpolation weights and their finite inverses
-- statement:
--   The normalized Hermite weight is expressed in both the original and the scaled local coordinate. The finite geometric polynomial computes its inverse jet over the dyadic integers.

import Definitions.hex_44.hex_b0.Def_SscDyadic
import Definitions.hex_c4.hex_60.Def_SscHermite
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div

namespace Ssc.D1

/-- The localization of the integers at 2, viewed as rational numbers of norm at most one. -/
def dyadicIntegers : Subring ℚ where
  carrier := {x | padicNorm 2 x ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := fun hx hy => padicNorm.nonarchimedean.trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change padicNorm 2 (x*y) ≤ 1
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_right hx (padicNorm.nonneg y)).trans (by simpa using hy)
  neg_mem' := by
    intro x hx
    change padicNorm 2 (-x) ≤ 1
    rw [padicNorm.neg]
    exact hx

/-- The complete Hermite weight as a polynomial in the original interpolation coordinate. -/
noncomputable def gridWeightPoly {a : ℕ} (rep : Grid a → ℤ) (u h : ℕ) (t : Grid a) : Polynomial ℚ :=
  ((Finset.univ.erase 0).erase t).prod (fun q =>
    (Polynomial.C (((rep t:ℚ)-rep q)⁻¹)*(Polynomial.X-Polynomial.C (rep q:ℚ)))^(h*(u-gridLevel q)))

/-- The shifted normalized Hermite weight at its own node. Each factor has constant one. -/
noncomputable def localGridWeight {a : ℕ} (rep : Grid a → ℤ) (u h : ℕ) (t : Grid a) : Polynomial ℚ :=
  ((Finset.univ.erase 0).erase t).prod (fun q =>
    (1 + Polynomial.C ((2:ℚ)^(a+1)/((rep t:ℚ)-rep q))*Polynomial.X)^(h*(u-gridLevel q)))

/-- A polynomial inverse of the local weight modulo the required power of the local variable. -/
noncomputable def inverseJet {R : Type} [CommRing R] (k : ℕ) (E : Polynomial R) : Polynomial R :=
  (Finset.range k).sum (fun j => (1-E)^j)

/-- Combine the supplied local Taylor polynomials, inverting the weight before reading
each truncated quotient. Only coefficients below the local order contribute. -/
noncomputable def recoverLocalJets {a : ℕ} (rep : Grid a → ℤ) (u h : ℕ)
    (jets : Grid a → Polynomial ℚ) : ℚ :=
  let order := fun t => h*(u-gridLevel t)
  let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
  combineJets nodes order (gridWeight rep u h) (fun t => -(rep t:ℚ)/(2:ℚ)^(a+1))
    (fun t j => (jets t * inverseJet (order t) (localGridWeight rep u h t)).coeff j)

end Ssc.D1


