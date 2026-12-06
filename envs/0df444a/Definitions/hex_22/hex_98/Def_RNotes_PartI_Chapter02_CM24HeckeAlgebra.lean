-- Prove2me | Definitions.hex_22.hex_98.Def_RNotes_PartI_Chapter02_CM24HeckeAlgebra
-- name    : RNotes_PartI_Chapter02_CM24HeckeAlgebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:59:06.240722+00:00
-- url     : https://prove2.me/theorems/229854c1-f497-5171-809a-bf1ce6dfd59f
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.CM24HeckeAlgebra
-- statement:
--   Support module `RNotes.PartI.Chapter02.CM24HeckeAlgebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.CM24HeckeAlgebra of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Hecke algebra machinery for Entry 2.4.2-2.4.4

This file provides the algebraic machinery for proving K value equalities
using modular polynomial traces and uniqueness arguments.

Key components:
1. trace_injective: The Fricke trace x + 125/x is injective on (12, ∞)
2. m11_radical_root: The m11 radical satisfies the quadratic factor
3. m13_of_quadratic: The elimination certificate for the m13 radical
-/

namespace RNotes.PartI.Chapter02.CM24HeckeAlgebra

/-- This is injectivity of the Fricke trace on a fixed positive branch.
    The threshold 12 is stronger than sqrt(125), so xy > 125. -/
theorem trace_injective {x y : ℝ}
    (hx : 12 < x) (hy : 12 < y)
    (h : x + 125/x = y + 125/y) : x = y := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith : 0 < x)
  have hy0 : y ≠ 0 := ne_of_gt (by linarith : 0 < y)
  have hprod : 125 < x * y := by
    have hp := mul_pos (show 0 < x - 12 by linarith)
      (show 0 < y - 12 by linarith)
    nlinarith [hp]
  have heq : (x - y) * (x * y - 125) = 0 := by
    field_simp [hx0, hy0] at h
    linear_combination h
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp heq).resolve_right (sub_pos.mpr hprod).ne')

/-- The m11 radical's trace satisfies the exact quadratic factor. -/
theorem m11_radical_root :
    let z : ℝ := -(125 + 45 * Real.sqrt 5) / 2
    z^2 + 125 * z + 1375 = 0 := by
  dsimp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The elimination certificate for the m13 radical. -/
theorem m13_of_quadratic (z s : ℝ)
    (hs : s^2 = 65)
    (hz : z^2 - (12450 + 1550 * s) * z - 2075000 - 257500 * s = 0) :
    z^4 - 24900 * z^3 - 5310000 * z^2 - 218750000 * z - 4281250000 = 0 := by
  have h : z^2 - 12450 * z - 2075000 = s * (1550 * z + 257500) := by
    linear_combination hz
  have h2 := congrArg (fun x : ℝ => x^2) h
  change (z^2 - 12450 * z - 2075000)^2 =
    (s * (1550 * z + 257500))^2 at h2
  rw [mul_pow, hs] at h2
  linear_combination h2

end RNotes.PartI.Chapter02.CM24HeckeAlgebra


