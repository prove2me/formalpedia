-- Prove2me | Definitions.hex_97.hex_60.Def_RNotes_PartI_Chapter01_ThirdIdentityRotations
-- name    : RNotes_PartI_Chapter01_ThirdIdentityRotations
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:34:33.622993+00:00
-- url     : https://prove2.me/theorems/9760fda6-8623-5f83-b84a-00843a0e5faa
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.ThirdIdentityRotations
-- statement:
--   Support module `RNotes.PartI.Chapter01.ThirdIdentityRotations` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.ThirdIdentityRotations of the rnote repository at 163a232e.

import Definitions.hex_3e.hex_57.Def_RNotes_PartI_Chapter01_Entry_1_2_2_First
import Definitions.hex_c8.hex_3c.Def_RNotes_PartI_Chapter01_ThirdIdentityAlgebra

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rotation assembly for the third identity of Entry 1.2.2

Equations (1.2.18)--(1.2.19), printed page 18 (PDF page 29), multiply
the first identity along a fifth-root orbit. We use its denominator-cleared
form, so the assembly also holds at zero parameters and zeros of the common
theta denominator. The analytic evaluation of the theta product is separate.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open scoped BigOperators

/-- Multiplication by a fifth root of unity preserves the convergence disk,
because its norm is one. No nonzero condition on the parameter is needed. -/
theorem sourceDomain_rotation (lambda r z : ℂ) (hz : z ^ 5 = 1)
    (hdom : sourceDomain lambda r) (j : ℕ) :
    sourceDomain lambda (z ^ j * r) := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)
  simpa only [sourceDomain, norm_mul, norm_pow, hn, one_pow, one_mul] using hdom

/-- The first identity at a rotated fifth root has the same three numerators
and denominator factor, since the fifth power of the parameter is unchanged. -/
theorem theta_rotation_eq (lambda r z : ℂ) (hz : z ^ 5 = 1)
    (hdom : sourceDomain lambda r) (j : ℕ) :
    T lambda (z ^ j * r) = NP lambda (r ^ 5) -
      (z ^ j * r) ^ 2 * NQ lambda (r ^ 5) - z ^ j * r * A lambda (r ^ 5) := by
  have hp : (z ^ j * r) ^ 5 = r ^ 5 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 5, pow_mul, hz, one_pow, one_mul]
  have h := firstCleared lambda (z ^ j * r) (sourceDomain_rotation lambda r z hz hdom j)
  rw [hp] at h
  linear_combination -h

/-- Normalize a rotated theta factor by its inverse root. The inverse is a
natural power `z^(5-j)`, retaining a polynomial statement at every parameter. -/
theorem normalized_theta_rotation (lambda r z : ℂ) (hz : z ^ 5 = 1)
    (hdom : sourceDomain lambda r) (j : ℕ) (hj : j < 5) :
    z ^ (5-j) * T lambda (z ^ j * r) =
      z ^ (5-j) * NP lambda (r ^ 5) - z ^ j * (r ^ 2 * NQ lambda (r ^ 5)) -
        r * A lambda (r ^ 5) := by
  have hi : z ^ (5-j) * z ^ j = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), hz]
  rw [theta_rotation_eq lambda r z hz hdom j]
  linear_combination -(z ^ j * r ^ 2 * NQ lambda (r ^ 5) + r * A lambda (r ^ 5)) * hi

/-- Multiplying the five rotated first identities gives the homogeneous
polynomial from equation (1.2.19). The inverse rotation factors multiply to
`z^15=1`, so no root factor or division remains in the product. -/
theorem theta_rotation_product (lambda r z : ℂ) (hz : IsPrimitiveRoot z 5)
    (hdom : sourceDomain lambda r) :
    (∏ j ∈ Finset.range 5, T lambda (z ^ j * r)) =
      NP lambda (r ^ 5) ^ 5 - (r ^ 2 * NQ lambda (r ^ 5)) ^ 5 -
        (r * A lambda (r ^ 5)) ^ 5 -
        5 * NP lambda (r ^ 5) * (r ^ 2 * NQ lambda (r ^ 5)) *
          (r * A lambda (r ^ 5)) ^ 3 -
        5 * NP lambda (r ^ 5) ^ 2 * (r ^ 2 * NQ lambda (r ^ 5)) ^ 2 *
          (r * A lambda (r ^ 5)) := by
  have hphase : (∏ j ∈ Finset.range 5, z ^ (5-j)) = 1 := by
    norm_num [Finset.prod_range_succ]
    calc
      z ^ 5 * z ^ 4 * z ^ 3 * z ^ 2 * z = (z ^ 5) ^ 3 := by ring
      _ = 1 := by rw [hz.pow_eq_one]; norm_num
  calc
    _ = ∏ j ∈ Finset.range 5, z ^ (5-j) * T lambda (z ^ j * r) := by
      rw [Finset.prod_mul_distrib, hphase, one_mul]
    _ = ∏ j ∈ Finset.range 5,
        (z ^ (5-j) * NP lambda (r ^ 5) - z ^ j * (r ^ 2 * NQ lambda (r ^ 5)) -
          r * A lambda (r ^ 5)) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact normalized_theta_rotation lambda r z hz.pow_eq_one hdom j
        (Finset.mem_range.mp hj)
    _ = _ := ThirdIdentityAlgebra.primitive_fifth_product z _ _ _ hz

end RNotes.PartI.Chapter01.Entry_1_2_2


