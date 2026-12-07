-- Prove2me | Definitions.hex_cb.hex_66.Def_LawsOfForm_QCalculus
-- name    : LawsOfForm_QCalculus
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:56:56.728552+00:00
-- url     : https://prove2.me/theorems/cb66a5f2-3561-5bb4-8862-65ec0e2addae
-- title:
--   The marks of the Q-calculus on four components
-- statement:
--   The operators on four Boolean entries represent the three quaternionic marks and the common componentwise mark. A representation assigns these transformations to elements of the quaternion group.
-- source:
--   L. H. Kauffman and A. M. Collings, 'The Q-Calculus: A Quaternion-Based Laws of Form System' (arXiv 2605.29246v2, 2026), Definition 1 and Theorem 1. The completeness of Q is listed as open by its authors and is not claimed.

import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace LawsOfForm

/-! The operators of the Q-calculus, after L. H. Kauffman and A. M. Collings, "The Q-Calculus: A
Quaternion-Based Laws of Form System" (arXiv 2605.29246v2, 2026), Definition 1. A value is a 4-tuple of values of
the primary arithmetic; `!` is the cross on one component. -/

/-- The value set: 4-tuples. -/
abbrev QTuple : Type := Bool × Bool × Bool × Bool

/-- (18): (a, b, c, d) under the i-mark is (b crossed, a, d, c crossed). -/
def qOpI (x : QTuple) : QTuple := (!x.2.1, x.1, x.2.2.2, !x.2.2.1)

/-- (19): (a, b, c, d) under the j-mark is (c crossed, d crossed, a, b). -/
def qOpJ (x : QTuple) : QTuple := (!x.2.2.1, !x.2.2.2, x.1, x.2.1)

/-- (20): (a, b, c, d) under the k-mark is (d crossed, c, b crossed, a). -/
def qOpK (x : QTuple) : QTuple := (!x.2.2.2, x.2.2.1, !x.2.1, x.1)

/-- (21): the mark crosses every component. -/
def qOpMark (x : QTuple) : QTuple := (!x.1, !x.2.1, !x.2.2.1, !x.2.2.2)

/-- The quaternion group Q8 (Mathlib's `QuaternionGroup 2`) acting by the operators: its generator `a 1` acts as
the i-mark and `xa 0` as the j-mark. A product acts as the composite, the right factor first. -/
def qRep : QuaternionGroup 2 → QTuple → QTuple
  | .a n => qOpI^[n.val]
  | .xa n => qOpJ ∘ qOpI^[n.val]

end LawsOfForm


