-- Prove2me | Definitions.hex_c8.hex_3c.Def_RNotes_PartI_Chapter01_ThirdIdentityAlgebra
-- name    : RNotes_PartI_Chapter01_ThirdIdentityAlgebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:33:17.222844+00:00
-- url     : https://prove2.me/theorems/c83c0720-1242-5ade-be07-8e002b3b9b43
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.ThirdIdentityAlgebra
-- statement:
--   Support module `RNotes.PartI.Chapter01.ThirdIdentityAlgebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.ThirdIdentityAlgebra of the rnote repository at 163a232e.

import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The finite algebra in Part I, Entry 1.2.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 18
(one-based PDF page 29), equation (1.2.19), evaluates a product over five
rotations. We prove its homogeneous, denominator-free form over a commutative
ring. Pairing inverse roots leaves two conjugate quantities whose sum and
product are both `-1`; this reduces the five-factor product to a quadratic
norm computation. No theta identity or analytic assumption enters this file.
-/

namespace RNotes.PartI.Chapter01.ThirdIdentityAlgebra

open scoped BigOperators

/-- The quadratic norm behind the fifth-root product. The two conjugate
root-pair sums have sum and product `-1`; expanding their norm produces the
coefficients `5` in the source's equation (1.2.19). -/
theorem conjugate_pair_norm {R : Type*} [CommRing R]
    (x y a s t : R) (hadd : s + t = -1) (hmul : s * t = -1) :
    (x-y-a) * ((x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*s) *
      ((x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*t) =
      x^5-y^5-a^5-5*x*y*a^3-5*x^2*y^2*a := by
  linear_combination
    (x-y-a)*(x*x+y*y+x*y+a*a)*(x*y-a*x+a*y)*hadd +
      (x-y-a)*(x*y-a*x+a*y)^2*hmul

/-- The homogeneous five-factor identity only needs the fifth cyclotomic
relation. Pair the rotations `1,4` and `2,3`, then take their quadratic norm.
The proof is valid in arbitrary characteristic and does not divide by `5`. -/
theorem five_factor_identity {R : Type*} [CommRing R]
    (z x y a : R) (hz : 1 + z + z^2 + z^3 + z^4 = 0) :
    (x-y-a) * (z^4*x-z*y-a) * (z^3*x-z^2*y-a) *
      (z^2*x-z^3*y-a) * (z*x-z^4*y-a) =
      x^5-y^5-a^5-5*x*y*a^3-5*x^2*y^2*a := by
  have hsum : (z + z^4) + (z^2 + z^3) = -1 := by
    linear_combination hz
  have hprod : (z + z^4) * (z^2 + z^3) = -1 := by
    linear_combination (z^3-z+1)*hz
  have hpair14 : (z^4*x-z*y-a)*(z*x-z^4*y-a) =
      (x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*(z+z^4) := by
    linear_combination (x^2*z-x^2-x*y*z^4+x*y*z^3-x*y+y^2*z-y^2)*hz
  have hpair23 : (z^3*x-z^2*y-a)*(z^2*x-z^3*y-a) =
      (x*x+y*y+x*y+a*a)+(x*y-a*x+a*y)*(z^2+z^3) := by
    linear_combination (x^2*z-x^2-x*y*z^2+x*y*z-x*y+y^2*z-y^2)*hz
  calc
    _ = (x-y-a) * ((z^4*x-z*y-a)*(z*x-z^4*y-a)) *
        ((z^3*x-z^2*y-a)*(z^2*x-z^3*y-a)) := by ring
    _ = _ := by
      rw [hpair14, hpair23]
      exact conjugate_pair_norm x y a _ _ hsum hprod

/-- The finite-product version of the homogeneous source formula. The term
with index zero uses `z^5 = 1`, so `z^(5-j)` represents the inverse rotation
without introducing division or negative exponents. -/
theorem primitive_fifth_product {R : Type*} [CommRing R] [IsDomain R]
    (z x y a : R) (hz : IsPrimitiveRoot z 5) :
    (∏ j ∈ Finset.range 5, (z^(5-j)*x-z^j*y-a)) =
      x^5-y^5-a^5-5*x*y*a^3-5*x^2*y^2*a := by
  have hcycl : 1 + z + z^2 + z^3 + z^4 = 0 := by
    have h := hz.geom_sum_eq_zero (by norm_num : 1 < (5 : ℕ))
    simpa [Finset.sum_range_succ] using h
  simpa [Finset.prod_range_succ, hz.pow_eq_one] using
    five_factor_identity z x y a hcycl

/-- A complete orbit of linear factors collapses to one fifth-power factor.
This is the local polynomial mechanism in the root-of-unity product proof
of Lemma 1.2.4, specialized to order five. -/
theorem primitive_fifth_linear_product {R : Type*} [CommRing R] [IsDomain R]
    (z x : R) (hz : IsPrimitiveRoot z 5) :
    (∏ j ∈ Finset.range 5, (1-z^j*x)) = 1-x^5 := by
  have h := primitive_fifth_product z 0 x (-1) hz
  norm_num at h
  simpa only [sub_eq_add_neg, add_comm] using h

/-- A finite q-Pochhammer product over all fifth-root rotations of its first
parameter is `(a^5;q^5)_n`. Induction on the truncation length uses the
linear orbit identity at each new factor; this is an exact finite identity,
with no convergence or nonvanishing assumptions. -/
theorem primitive_fifth_finite_qpoch {R : Type*} [CommRing R] [IsDomain R]
    (z a q : R) (hz : IsPrimitiveRoot z 5) (n : ℕ) :
    (∏ j ∈ Finset.range 5, RNotes.Upstream.finiteQPoch (z^j*a) q n) =
      RNotes.Upstream.finiteQPoch (a^5) (q^5) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [RNotes.Upstream.finiteQPoch_succ, Finset.prod_mul_distrib]
    rw [ih]
    have horbit : (∏ j ∈ Finset.range 5, (1-z^j*a*q^n)) = 1-a^5*(q^5)^n := by
      calc
        _ = ∏ j ∈ Finset.range 5, (1-z^j*(a*q^n)) := by
          apply Finset.prod_congr rfl
          intro j hj
          ring
        _ = 1-(a*q^n)^5 := primitive_fifth_linear_product z (a*q^n) hz
        _ = _ := by simp only [mul_pow, ← pow_mul]; rw [Nat.mul_comm n 5]
    rw [horbit]

end RNotes.PartI.Chapter01.ThirdIdentityAlgebra


