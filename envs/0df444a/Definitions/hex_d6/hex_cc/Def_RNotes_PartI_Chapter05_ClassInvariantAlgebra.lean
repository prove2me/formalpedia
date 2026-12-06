-- Prove2me | Definitions.hex_d6.hex_cc.Def_RNotes_PartI_Chapter05_ClassInvariantAlgebra
-- name    : RNotes_PartI_Chapter05_ClassInvariantAlgebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:54.216476+00:00
-- url     : https://prove2.me/theorems/d6cc4476-105c-5191-a17e-46785c8f983f
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariantAlgebra
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariantAlgebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariantAlgebra of the rnote repository at 70aab5fc.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Class invariant algebra for Entry 5.4.1-5.4.4

This file provides the algebraic machinery for proving Entry 5.4.1-5.4.4,
which involve continued fractions evaluated at class invariants.

Key results:
1. cf23: Entry 5.4.3 algebraic verification
2. cf31: Entry 5.4.4 algebraic verification
3. cf39: Entry 5.4.2 algebraic verification
4. cf47: Entry 5.4.1 algebraic verification
-/

namespace RNotes.PartI.Chapter05.ClassInvariantAlgebra

/-- Entry 5.4.3: 1 - u²/(1 - u³/1) = 0 when u³ + u² - 1 = 0. -/
theorem cf23 (u : ℝ) (hu : 0 < u)
    (h : u^3 + u^2 - 1 = 0) :
    1 - u^2/(1-u^3/1) = 0 := by
  have he : 1-u^3=u^2 := by linarith
  rw [div_one, he, div_self (pow_ne_zero _ hu.ne')]
  ring

/-- Entry 5.4.4: 1 - u/(1 - u³/1) = 0 when u³ + u - 1 = 0. -/
theorem cf31 (u : ℝ) (hu : 0 < u)
    (h : u^3 + u - 1 = 0) :
    1 - u/(1-u^3/1) = 0 := by
  have he : 1-u^3=u := by linarith
  rw [div_one, he, div_self hu.ne']
  ring

/-- Entry 5.4.2: 1 - u/(1 - u²/(1 - u³/1)) = 0 when u⁴ - u³ - u² - u + 1 = 0. -/
theorem cf39 (u : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (h : u^4-u^3-u^2-u+1=0) :
    1-u/(1-u^2/(1-u^3/1))=0 := by
  have h3 : 0 < 1-u^3 :=
    sub_pos.mpr (pow_lt_one₀ hu.le hu1 (by decide))
  have h2 : 1-u^2/(1-u^3)=u := by
    field_simp [h3.ne']
    linear_combination h
  rw [div_one,h2,div_self hu.ne']
  ring

/-- Entry 5.4.1: 1 - u/(1 - u²/(1 - u³/(1 - u⁴/1))) = 0 when u⁵ + 2u⁴ + 2u³ + u² - 1 = 0. -/
theorem cf47 (u : ℝ) (hu : 0 < u)
    (h : u^5+2*u^4+2*u^3+u^2-1=0) :
    1-u/(1-u^2/(1-u^3/(1-u^4/1)))=0 := by
  have hp : u^6+u^5-u^3-u^2-u+1=0 := by
    linear_combination (u-1)*h
  have h4 : 0 < 1-u^4 := by
    nlinarith [pow_pos hu 5,pow_pos hu 4,pow_pos hu 3,pow_pos hu 2]
  have h34 : 0 < 1-u^4-u^3 := by
    nlinarith [pow_pos hu 5,pow_pos hu 4,pow_pos hu 3,pow_pos hu 2]
  have h3 : 1-u^3/(1-u^4)=(1-u^4-u^3)/(1-u^4) := by
    field_simp [h4.ne'] <;> ring
  have h2 : 1-u^2/((1-u^4-u^3)/(1-u^4))=u := by
    field_simp [h4.ne',h34.ne']
    linear_combination hp
  rw [div_one,h3,h2,div_self hu.ne']
  ring

end RNotes.PartI.Chapter05.ClassInvariantAlgebra


