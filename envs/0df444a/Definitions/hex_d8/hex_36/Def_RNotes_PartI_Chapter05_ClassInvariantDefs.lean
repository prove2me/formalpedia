-- Prove2me | Definitions.hex_d8.hex_36.Def_RNotes_PartI_Chapter05_ClassInvariantDefs
-- name    : RNotes_PartI_Chapter05_ClassInvariantDefs
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:40:57.766397+00:00
-- url     : https://prove2.me/theorems/d836a913-bd2c-5bd4-8996-15d963d2914b
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariantDefs
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariantDefs` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariantDefs of the rnote repository at 163a232e.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 5, Section 5.4: singular moduli

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 137,
one-based PDF page 145.

`k := k(q)`, `0 < k < 1`, is the modulus, `k' = √(1-k^2)` the complementary
modulus, `K = K(k)`, `K' = K(k')` the complete elliptic integrals of the first
kind.  If `K'/K = √n` then `k = k_n` is the singular modulus and
`k'_n = √(1 - k_n^2)`; `q_n = exp(-π√n)`.
-/

namespace RNotes.PartI.Chapter05.ClassInvariantDefs

open MeasureTheory intervalIntegral

/-- The complete elliptic integral of the first kind,
`K(k) = ∫_0^{π/2} dφ / √(1 - k^2 sin^2 φ)`. -/
noncomputable def completeEllipticK (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)

/-- Complementary modulus `k' = √(1 - k^2)`. -/
noncomputable def compl (k : ℝ) : ℝ := Real.sqrt (1 - k ^ 2)

/-- `k` is the singular modulus `k_n`: `0 < k < 1` and `K(k')/K(k) = √n`. -/
def IsSingularModulus (n : ℝ) (k : ℝ) : Prop :=
  0 < k ∧ k < 1 ∧ completeEllipticK (compl k) / completeEllipticK k = Real.sqrt n

end RNotes.PartI.Chapter05.ClassInvariantDefs


