-- Prove2me | Definitions.hex_bb.hex_f9.Def_T69P06DoubleCover
-- name    : T69P06DoubleCover
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:22:03.919786+00:00
-- url     : https://prove2.me/theorems/bbf94f92-dccf-551a-aaec-34a51df47d1d
-- title:
--   Clause falsification cubes and double-cover correction over F₂
-- statement:
--   The definitions represent clause-falsification cubes using the clause-indicator convention from P06LocalCover. Compatible clause pairs define their nonempty intersection cube by the union of their literal sets, avoiding duplicate factors; incompatible pairs contribute zero. IsDoubleCover states exact equality of the Boolean violation sets and forbids coverage by three distinct clauses. The target theorem concludes a formal polynomial identity.
-- source:
--   P06 candidate event P06:403; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

namespace P06DoubleCover

abbrev F2 := ZMod 2
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) F2
abbrev Literal (k : ℕ) := Fin k × Bool

/-- The falsity indicator for a literal, as in P06LocalCover. -/
noncomputable def falseLiteralPolynomial {k : ℕ} (lit : Literal k) : Poly k :=
  if lit.2 then 1 + MvPolynomial.X lit.1 else MvPolynomial.X lit.1

/-- The polynomial indicating that all literals in a clause are false. -/
noncomputable def clauseViolation {k : ℕ} (clause : Finset (Literal k)) : Poly k :=
  ∏ lit ∈ clause, falseLiteralPolynomial lit

/-- The affine polynomial whose value one denotes a target violation. -/
noncomputable def affineTarget {k : ℕ} (constant : F2) (coeff : Fin k → F2) : Poly k :=
  MvPolynomial.C constant + ∑ i : Fin k, MvPolynomial.C (coeff i) * MvPolynomial.X i

/-- Two cubes have nonempty intersection precisely when their literals are compatible. -/
def compatible {k : ℕ} (left right : Finset (Literal k)) : Prop :=
  ∀ l ∈ left, ∀ r ∈ right, l.1 = r.1 → l.2 = r.2

/-- The multilinear indicator of an intersection cube. Incompatible intersections
are empty and therefore have indicator zero; a compatible intersection uses the
set union, so a shared falsity factor occurs only once. -/
noncomputable def intersectionViolation {k : ℕ} (left right : Finset (Literal k)) : Poly k := by
  classical
  exact if compatible left right then
    ∏ lit ∈ left ∪ right, falseLiteralPolynomial lit
  else 0

/-- Sum the intersections over each unordered pair exactly once, using list indices. -/
noncomputable def pairIntersectionCorrection {k : ℕ}
    (clauses : Finset (Finset (Literal k))) : Poly k := by
  classical
  let ordered := clauses.toList
  exact ∑ i : Fin ordered.length, ∑ j : Fin ordered.length,
    if i.val < j.val then intersectionViolation (ordered.get i) (ordered.get j) else 0

/-- Exact coverage of the affine target's violation set, together with the
absence of any assignment covered by three distinct clause-violation cubes. -/
def IsDoubleCover {k : ℕ} (clauses : Finset (Finset (Literal k)))
    (constant : F2) (coeff : Fin k → F2) : Prop :=
  (∀ assignment : Fin k → F2,
    MvPolynomial.eval assignment (affineTarget constant coeff) = 1 ↔
      ∃ clause ∈ clauses,
        MvPolynomial.eval assignment (clauseViolation clause) = 1) ∧
  (∀ assignment : Fin k → F2, ∀ a b c : Finset (Literal k),
    a ∈ clauses → b ∈ clauses → c ∈ clauses → a ≠ b → a ≠ c → b ≠ c →
    MvPolynomial.eval assignment (clauseViolation a) = 1 →
    MvPolynomial.eval assignment (clauseViolation b) = 1 →
    MvPolynomial.eval assignment (clauseViolation c) = 1 → False)


end P06DoubleCover


