-- Prove2me | Definitions.hex_c4.hex_26.Def_T69TVLabelHiding
-- name    : T69TVLabelHiding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T10:51:38.130704+00:00
-- url     : https://prove2.me/theorems/c426d881-23e9-5d53-b6b5-37624bf859c9
-- title:
--   Finite joint-mass total variation quantities
-- statement:
--   For finite label and output sets, these definitions give joint probability masses, positive and negative real parts, joint and marginal total variation, and the resulting cancellation sum.
-- source:
--   TradeCatLabs research event P05:v2:20261129T121900Z:01, Git revision 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite probability distributions on a group label and an output.  The total
variation convention is one half of the L1 distance.  Hiding the group means
marginalizing it out; no equality of the two group marginals is assumed.
-/

namespace TVLabelHiding

variable {G X : Type*} [Fintype G] [Fintype X]

def positivePart (z : ℝ) : ℝ := max z 0

def negativePart (z : ℝ) : ℝ := max (-z) 0

def IsJointProbability (P : G → X → ℝ) : Prop :=
  (∀ g x, 0 ≤ P g x) ∧ ∑ g : G, ∑ x : X, P g x = 1

noncomputable def jointTV (P Q : G → X → ℝ) : ℝ :=
  (∑ g : G, ∑ x : X, |P g x - Q g x|) / 2

noncomputable def outputTV (P Q : G → X → ℝ) : ℝ :=
  (∑ x : X, |∑ g : G, (P g x - Q g x)|) / 2

def hidingLoss (P Q : G → X → ℝ) : ℝ :=
  ∑ x : X,
    min (∑ g : G, positivePart (P g x - Q g x))
        (∑ g : G, negativePart (P g x - Q g x))

end TVLabelHiding


