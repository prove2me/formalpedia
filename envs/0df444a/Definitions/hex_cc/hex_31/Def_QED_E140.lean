-- Prove2me | Definitions.hex_cc.hex_31.Def_QED_E140
-- name    : QED_E140
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:48:53.945695+00:00
-- url     : https://prove2.me/theorems/cc316635-21bb-4c37-9c6e-d8834ea6c5a4
-- title:
--   QED-E140 statement definitions
-- statement:
--   Definitions for the QED problem QED-E140, ending with the proposition `Claim`.
--
--   Decide whether there exist $x,y\in\mathbb R$ such that $\sqrt{x^2+y^2}$, $\sqrt{(x-1)^2+y^2}$, $\sqrt{x^2+(y-1)^2}$ and $\sqrt{(x-1)^2+(y-1)^2}$ are all rational. (Any such $x,y$ are automatically rational.)
-- source:
--   QED open problem QED-E140, https://floration.github.io/QED/#QED-E140

import Mathlib
/-! QED-E140: A point at rational distance from all four corners of a square
Is there a point in the plane whose distances to all four corners of the unit square are rational numbers? Points at rational distance from three of the corners are dense in the plane, but no point has been found that also works for the fourth corner, and no one has shown that none exists.
Informal statement: Decide whether there exist $x,y\in\mathbb R$ such that $\sqrt{x^2+y^2}$, $\sqrt{(x-1)^2+y^2}$, $\sqrt{x^2+(y-1)^2}$ and $\sqrt{(x-1)^2+(y-1)^2}$ are all rational.
Formalization notes: Claim asserts existence of real x, y such that each of the four Euclidean
distances (written with `Real.sqrt` of a nonnegative quantity, so no junk values arise) equals the
image of some rational number. The point is allowed anywhere in the plane (inside, on, or outside
the square), matching the standard problem. Proving ¬Claim = no such point exists.
-/
namespace OpenProblems.QEDE140
noncomputable section

def Claim : Prop :=
  ∃ x y : ℝ,
    (∃ q : ℚ, Real.sqrt (x ^ 2 + y ^ 2) = (q : ℝ)) ∧
    (∃ q : ℚ, Real.sqrt ((x - 1) ^ 2 + y ^ 2) = (q : ℝ)) ∧
    (∃ q : ℚ, Real.sqrt (x ^ 2 + (y - 1) ^ 2) = (q : ℝ)) ∧
    (∃ q : ℚ, Real.sqrt ((x - 1) ^ 2 + (y - 1) ^ 2) = (q : ℝ))

end
end OpenProblems.QEDE140


