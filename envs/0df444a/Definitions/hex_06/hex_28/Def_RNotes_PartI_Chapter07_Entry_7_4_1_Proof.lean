-- Prove2me | Definitions.hex_06.hex_28.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Proof
-- name    : RNotes_PartI_Chapter07_Entry_7_4_1_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:20:37.695102+00:00
-- url     : https://prove2.me/theorems/0628eb67-24b2-52e9-9b60-6b115c3e9224
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_4_1_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_4_1_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_4_1_Proof of the rnote repository at 70aab5fc.

import Definitions.hex_ae.hex_f6.Def_RNotes_PartI_Chapter07_Entry_7_4_1
import Definitions.hex_22.hex_c7.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Components

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 7.4.1 Proof

The generalized Rogers-Ramanujan continued fraction and its asymptotic
expansion from Andrews-Berndt Part I, printed pages 193-195, equation
(7.4.1).

The entry describes the asymptotic behavior of R(a, e^{-x}) as x → 0+,
with explicit coefficients through degree 3 and a qualitative assertion
that every coefficient from degree 2 onward has a factor of a*(1-a).

NOTE: The printed formula shows only x, x^2, x^3 terms then "- ...."
There are no degree-4 through degree-6 coefficients printed.
Page 195 contains (7.4.11) for R(1,e^-x) and Theorem 7.4.1 for C(a,e^-x)
(a DIFFERENT object, the cubic continued fraction), NOT more of (7.4.1).
-/

namespace RNotes.PartI.Chapter07.Entry_7_4_1_Proof

open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes
open scoped BigOperators
open Filter Topology Asymptotics

/-! ## Main theorem -/

/-- Entry 7.4.1 cubic approximation: asymptotic expansion of the generalized
Rogers-Ramanujan continued fraction.

CORRECTED 2026-09-20. The original statement was false:
1. Missing the leading factor c0(a) = 2/(1+sqrt(1+4a))
2. Used two-sided filter nhds 0 instead of right-sided atZeroPos

The source (Andrews-Berndt Part I, p.193-195) gives:
  R(a, e^{-x}) ~ c0(a) * exp(exponentPrefix(a,x)) as x -> 0+

where c0(a) = (-1 + sqrt(1+4a))/(2a) = 2/(1+sqrt(1+4a)).

NOTE: The hypothesis `ha : 0 < a` is NOT in the printed statement
(which only says "As x -> 0+"). It is a documented domain fix approved
by MASTER: the book's proof at (7.4.4) takes the positive root
"since r(a,0) > 0", which requires a > 0 for the expression to be
well-defined.

The `entry_7_4_1_cubic` theorem covers ALL explicit coefficients in
the printed formula (x, x^2, x^3). The only uncovered assertion is the
qualitative divisibility claim: "each term beginning with the second
has a factor of a*(1-a)".
-/
theorem entry_7_4_1_cubic
    (a : ℝ) (ha : 0 < a) :
    (fun x => R a x - cubicApprox a x) =o[atZeroPos] (fun x => x ^ 3) := by
  -- Proof requires:
  -- 1. Prove convergence of the continued fraction for a > 0, x > 0
  -- 2. Derive the functional equation R(a,x) = 1/(1 + a*exp(-x)*R(a*exp(-x),x))
  -- 3. Prove the cubic defect is O(x^4) uniformly in the parameter orbit
  -- 4. Prove stability/contraction to get the O(x^4) remainder
  -- 5. Apply cubic_of_quartic_remainder to get o(x^3)
  -- See ChatGPT Q8069 for the full proof strategy.
  exact RNotes.PartI.Chapter07.Entry_7_4_1_Components.cubic_of_quartic_remainder
    (RNotes.PartI.Chapter07.Entry_7_4_1_Components.cubic_defect_O_x4 a ha)

end RNotes.PartI.Chapter07.Entry_7_4_1_Proof


