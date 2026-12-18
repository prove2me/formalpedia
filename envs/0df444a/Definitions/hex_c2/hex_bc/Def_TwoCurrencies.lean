-- Prove2me | Definitions.hex_c2.hex_bc.Def_TwoCurrencies
-- name    : TwoCurrencies
-- status  : Definition
-- author  : @zangetsu
-- created : 2026-12-18T01:10:50.855145+00:00
-- url     : https://prove2.me/theorems/c2bc7f3d-0307-5be2-a19a-ac17922fac1b
-- title:
--   Two-currency costs: pairs, Pareto order, scalarizations
-- statement:
--   The cost pair $\mathrm{Cost} = \mathrm{Nat} \times \mathrm{Nat}$ (bits, actions) with coordinate-wise addition, the coordinate-wise Pareto partial order (proved not total), and the class of monotone scalarizations $\mathrm{Cost} \to \mathrm{Nat}$ together with the faithfulness predicates for both coordinate orders.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/TwoCurrencies.lean whole file, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/TwoCurrencies.lean; programme record Run 1493; summary paper v11, doi:10.5281/zenodo.25345243

-- Generated from TwoCurrencies.lean by skeleton subtraction: Node and Inline theorem spans
-- deleted; Def-material and def-embedded declarations kept verbatim (namespace kept).
-- Project imports rewritten to Def bundles; Mathlib imports are the union over the closure.
import Mathlib.Tactic

/-!
# TwoCurrencies - THE TWO-CURRENCIES PRINCIPLE AT TOY SCALE: A COST IS A PAIR
[bits, actions], COMPOSITIONS ADD PER COORDINATE, AND A TOY WORLD WHERE THE
SCALAR SUM GIVES THE WRONG VERDICT WHILE THE PAIR GIVES THE RIGHT ONE

THE ONE QUESTION: can the principle "a composition costs in two currencies, and
they do not add" be made a theorem rather than a slogan - a monoid of cost
pairs with per-coordinate composition, the honest class of single-figure
readings (monotone scalarizations) shown to be UNFAITHFUL to the two coordinate
orders at once, the Pareto order shown to be a genuine partial order with
incomparable elements, and a toy world where the scalarized verdict is WRONG
and the pair's verdict is RIGHT?

FIG 12 (quoted): "A composition costs in two currencies, and they do not add.
Bits price the description. Actions price finding out whether it holds...
Summing them into one figure is the error this names, not the fix for it."

WHAT THIS FILE IS: a fully finite, self-contained toy. Every carrier is `Nat`,
every order is decidable, every claim is a closed decidable proposition
(`decide`) or a short arithmetic proof (`omega`). Nothing is asymptotic; there
is no paper layer and nothing is consumed.

WHAT IS PROVED (exactly what the file contains).
- THE COST MONOID: `Cost = Nat × Nat` [bits, actions]; `costAdd` adds PER
  COORDINATE; associativity, commutativity, both identities; the coordinate
  projections of a composite; strict monotonicity per coordinate; and
  monotonicity of `costAdd` in the Pareto order (each argument, and both).
- SCALARIZATION: the honest class `IsScalarization s := s` is monotone in the
  Pareto order - which is exactly monotone in both coordinates. The class is
  non-empty (the sum, the max, a lexicographic order are members). The sum is
  STRICTLY monotone on strict Pareto dominance: it is not a strawman.
- THE SEPARATION: no function at all - hence no scalarization - is strictly
  faithful to BOTH coordinate orders (`no_faithful_scalarization`). On the
  pair `(2,0)` [many bits, no actions] vs `(0,1)` [no bits, one action], every
  scalarization either TIES the Pareto-incomparable pair or INVERTS one of the
  two orders on it (`scalarization_ties_or_inverts`).
- THE PARETO ORDER: reflexive, transitive, antisymmetric - a partial order -
  and provably not total: `(2,0)` and `(0,1)` are incomparable.
- THE TOY WORLD: the task "find the first `true` in a bit string". The scan is
  a short program with a COUNTED action cost (a real recursion over the
  string); the table is a long description with one action. Under a step
  budget the table is feasible and the scan is not, while the SUM ranks the
  scan strictly cheaper - the scalar verdict is wrong. Under a description
  budget the verdicts mirror, and the sum happens to agree there: the pair
  carries both worlds, no single figure is right in both.

WHAT IS NOT PROVED (named, never claimed): nothing here is a claim about P vs
NP, SAT, circuits, or hardness in the real world. The toy's bit counts are
STIPULATED description lengths (the action counts of the scan are computed by
an actual recursion; the bit counts are bookkeeping for the description of a
procedure, declared outright). The general lesson - a scalarization is a
quotient of the cost monoid and quotients lose the incomparabilities - is
proved only at the finite scale below.

THE HONEST SCOPE: the pair is the object; a scalar is a decision procedure
over it, and a decision procedure is not the cost. Every hypothesis here is a
FILTER on the receipts, never a claim about the world. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace TwoCurrencies

/-! ### 0. THE COST PAIR AND ITS COORDINATE-WISE ALGEBRA -/

/-- A cost: the pair `(bits, actions)`. Bits price the DESCRIPTION, actions
price finding out whether it HOLDS. The pair is the object - there is no
single figure in it. -/
abbrev Cost : Type := Nat × Nat







































/-! ### 1. SCALARIZATION (the honest class of "summing into one figure") -/

















/-! ### 2. THE SEPARATION (no one figure is faithful to both currencies) -/

/-- A cost expensive to DESCRIBE and free to CHECK. -/
def manyBits : Cost := (2, 0)

/-- A cost cheap to DESCRIBE and expensive to CHECK. -/
def manyActions : Cost := (0, 1)



/-- Strict faithfulness to BOTH coordinate orders: a coordinate that is
strictly worse must be ranked strictly worse, whatever the other coordinate.
-/
def FaithfulBoth (s : Cost → Nat) : Prop :=
  (∀ c d : Cost, c.1 < d.1 → s c < s d) ∧
  (∀ c d : Cost, c.2 < d.2 → s c < s d)









/-! ### 3. THE PARETO READING (a partial order, with incomparable elements) -/





/-! ### 4. THE TOY WORLD (the capstone: the pair decides, the sum does not)

The task: find the first `true` in a bit string of length 8. Two procedures:
the SCAN (a short program that walks the string - many actions, counted by a
real recursion) and the TABLE (the answers written out - a long description,
one action). The world has a resource budget and its verdict is whether a
procedure fits it. The bit counts are STIPULATED description lengths; the
scan's action count is COMPUTED.
-/





















































/-! ### 5. THE NAMED GAPS (remarks - never claimed)

(a) THE BIT COUNTS: the description lengths `scanBits` and `tableBits` are
    STIPULATED bookkeeping - how many bits the program text takes. The scan's
    ACTION count is computed by a real recursion; its bit count is not.
(b) THE GENERAL LESSON: the toy proves `no_faithful_scalarization` and the
    partial order's incomparability - a scalarization is a QUOTIENT of the
    cost monoid, and quotients lose exactly the incomparabilities. Whether a
    given world's verdict is a scalarization or a coordinate is a property of
    the WORLD (the two worlds above answer differently), not of the costs.
(c) THE HARDNESS READING: in the step-budget world the verdict lives in the
    ACTION currency, not the bits - the corridor's invariant's toy instance.
    This is a toy; nothing here claims P = NP, P != NP, or hardness of any
    real problem.
(d) THE TWO-GRADE DISCIPLINE: the formal grade stays open; the toy certifies
    the SHAPE of the principle, never the world's real cost function.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited) -/



end TwoCurrencies


