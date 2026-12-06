-- Prove2me | Definitions.hex_06.hex_77.Def_RNotes_PartIII_Chapter06_EtaNormalizedMatrix
-- name    : RNotes_PartIII_Chapter06_EtaNormalizedMatrix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:05:17.911889+00:00
-- url     : https://prove2.me/theorems/06771c7e-7469-5e83-8d51-ccf035f97d29
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaNormalizedMatrix
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaNormalizedMatrix` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaNormalizedMatrix of the rnote repository at 70aab5fc.

import Definitions.hex_43.hex_05.Def_RNotes_PartIII_Chapter06_EtaEuclideanStep

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaEuclideanArithmetic
open Complex EtaSCocycle

/-- Exact Dedekind eta multiplier for every normalized determinant-one integral
matrix (0<=a<c). The sole analytic input is the eta product S law; the whole
Euclidean induction, reciprocal phase and root branches are proved here. -/
theorem etaProduct_normalized_of_S
    (hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w)
    {a c : ℕ} {b d : ℤ} (hc : 0 < c) (hac : a < c)
    (hdet : (a : ℤ) * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    EtaProductPhase.etaProduct (mobius a b c d z) =
      phaseFactor a c d * EtaSPhase.sFactor ((c : ℂ) * z + d) * EtaProductPhase.etaProduct z := by
  induction c using Nat.strong_induction_on generalizing a b d with
  | h c ih =>
    by_cases ha0 : a = 0
    · subst a
      obtain ⟨hc1, hb⟩ := EtaEuclideanBase.zero_leading_classification hc hdet
      subst c
      subst b
      rw [phaseFactor_zero]
      have he := EtaEuclideanBase.etaProduct_base_of_S hS d hz
      simpa [mobius, mul_comm, mul_left_comm, mul_assoc] using he
    · have ha : 0 < a := Nat.pos_of_ne_zero ha0
      apply etaProduct_step_of_S hS ha hc hdet hz
      simpa only [Int.cast_sub, Int.cast_mul] using
        (ih a hac (a := reduceA a c) (b := reduceN a c * b - d) (d := b)
          ha (reduceA_lt ha) (reduce_det ha hdet))

end RNotes.PartIII.Chapter06.EtaEuclideanArithmetic


