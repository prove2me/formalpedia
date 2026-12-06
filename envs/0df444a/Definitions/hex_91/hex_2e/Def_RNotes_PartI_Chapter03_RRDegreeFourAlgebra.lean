-- Prove2me | Definitions.hex_91.hex_2e.Def_RNotes_PartI_Chapter03_RRDegreeFourAlgebra
-- name    : RNotes_PartI_Chapter03_RRDegreeFourAlgebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:53.619512+00:00
-- url     : https://prove2.me/theorems/912ee157-d0c3-5d61-bea7-a99c577943f8
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRDegreeFourAlgebra
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRDegreeFourAlgebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRDegreeFourAlgebra of the rnote repository at 70aab5fc.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Degree-four algebraic identity for Entry 3.2.13

This file provides the algebraic elimination certificate for Entry 3.2.13.

Let x = R(q), y = R(q^2), z = R(q^4). The degree-two relations from Entry 3.2.10(a)
give F = y - x^2 - x*y^2*(y+x^2) = 0 and G = z - y^2 - y*z^2*(z+y^2) = 0.

The degree-four relation T = (x^5+z^5)*(xz-1) + x^5*z^5 + xz - 5*x^2*z^2*(xz-1)^2 = 0
follows from F = G = 0 via polynomial elimination.

This proof uses exact integer-polynomial identities with ring normalization,
no cancellation of (1-p), and no resultant machinery.
-/

namespace RNotes.PartI.Chapter03.RRDegreeFourAlgebra

/-- The degree-four algebraic identity from Entry 3.2.13.
    Given the degree-two relations F = 0 and G = 0, prove T = 0. -/
theorem degree_four_algebra (x y z : ℝ)
    (hx : 0 < x) (hz : 0 < z)
    (hf : y - x^2 = x * y^2 * (y + x^2))
    (hg : z - y^2 = y * z^2 * (z + y^2)) :
    (x^5 + z^5) * (x * z - 1) + x^5 * z^5 + x * z =
      5 * x^2 * z^2 * (x * z - 1)^2 := by
  let p := x * z
  let d := 1 - p
  let F := y - x^2 - x * y^2 * (y + x^2)
  let G := z - y^2 - y * z^2 * (z + y^2)
  let H := x * d * y^2 + z^2 * y - p
  let T := (x^5 + z^5) * (x * z - 1) + x^5 * z^5 + x * z - 5 * x^2 * z^2 * (x * z - 1)^2
  let A := x^2 * d * (z^4 - x * d^3) * y - x^5 * d^2 - p^2 * d * (p^2 - 3 * p + 1) + x * z^6
  let B := (x^2 * z^4 - x^3 * d^3) * y^2 + (-x^5 * d * (d^2 + 1) + p^4 + p^3) * y
       - x^7 * d + x^2 * (-p^3 + 6 * p^2 - 4 * p + 1) - x * z^4
  have hF : F = 0 := by
    dsimp [F]
    exact sub_eq_zero.mpr hf
  have hG : G = 0 := by
    dsimp [G]
    exact sub_eq_zero.mpr hg
  have hp : 0 < 1 + p := by dsimp [p]; positivity
  have hHmul : (1 + p) * H = 0 := by
    calc
      (1 + p) * H = z^2 * F - x * G := by
        dsimp [p, d, F, G, H]
        ring
      _ = 0 := by rw [hF, hG]; ring
  have hH : H = 0 :=
    (mul_eq_zero.mp hHmul).resolve_left hp.ne'
  have hTmul : -(x^2) * T = 0 := by
    calc
      -(x^2) * T = A * F + B * H := by
        dsimp [A, B, F, H, T, d, p]
        ring
      _ = 0 := by rw [hF, hH]; ring
  have hx2 : -(x^2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 hx.ne')
  have hT : T = 0 :=
    (mul_eq_zero.mp hTmul).resolve_left hx2
  dsimp [T] at hT
  exact sub_eq_zero.mp hT

end RNotes.PartI.Chapter03.RRDegreeFourAlgebra


