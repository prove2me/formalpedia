-- Prove2me | Definitions.hex_ae.hex_f6.Def_RNotes_PartI_Chapter07_Entry_7_4_1
-- name    : RNotes_PartI_Chapter07_Entry_7_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:16:16.984721+00:00
-- url     : https://prove2.me/theorems/aef69b9a-7471-56a0-ab0b-452ab7a7cbf0
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_4_1 of the rnote repository at 70aab5fc.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 7.4.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed
pages 193--195 (one-based PDF pages 200--202), equations (7.4.1) and
(7.4.10). Candidate: `AB-LN-P1-C07-ENTRY-07.04.01-P01`.
-/

namespace RNotes.PartI.Chapter07.Entry_7_4_1

open Filter Asymptotics

/-- The generalized Rogers--Ramanujan continued fraction truncated after
`n` numerators, evaluated backwards. -/
noncomputable def tail (a x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + a * Real.exp (-(k + 1 : ℕ) * x) / tail a x n (k + 1)

/-- `R(a,e^{-x})` as the limit of finite source continued fractions. -/
noncomputable def R (a x : ℝ) : ℝ :=
  limUnder atTop (fun n => 1 / tail a x n 0)

/-- The explicitly printed cubic prefix of the exponent in (7.4.1). -/
noncomputable def exponentPrefix (a x : ℝ) : ℝ :=
  a * x / (1 + 4 * a) -
    a * (1 - a) * x ^ 2 / (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ)) +
    a * (1 - a) * (1 - 14 * a) * x ^ 3 / (6 * (1 + 4 * a) ^ 4)

/-- `AB-LN-P1-C07-ENTRY-07.04.01-P01` transcription status.

CORRECTED 2026-09-20 per MASTER audit of printed pages 193 and 195:
- Printed (7.4.1) shows only x, x^2, x^3 coefficients then "- ...."
- There are NO degree-4 through degree-6 coefficients printed
- There is NO O(x^7) remainder printed
- Page 195 contains (7.4.11) for R(1,e^-x) and Theorem 7.4.1 for C(a,e^-x)
  (a DIFFERENT object, the cubic continued fraction), NOT more of (7.4.1)

Therefore `entry_7_4_1_cubic` already covers ALL explicit coefficients in the
printed formula. The only uncovered assertion is the qualitative divisibility
claim: "each term beginning with the second has a factor of a(1-a)".

NOTE: The proof adds `ha : 0 < a`. This hypothesis is NOT in the printed
statement (which only says "As x -> 0+"). It is a documented domain fix
approved by MASTER: the book's proof at (7.4.4) takes the positive root
"since r(a,0) > 0", which requires a > 0 for the expression to be well-defined.
-/
def candidateTranscriptionStatus : String :=
  "entry_7_4_1_cubic covers all explicit coefficients in printed (7.4.1);
   only the all-orders a*(1-a) factor assertion remains unformalized"

/-- The printed statement does not give a general coefficient formula for
the ellipsis; it only says that every coefficient from degree two onward is
divisible by `a(1-a)`. -/
def sourceOmission : String :=
  "Equation (7.4.1) contains an ellipsis and gives no general coefficient formula."

/-- The source leading factor, written in a form regular at a = 0.
    c0(a) = (-1 + sqrt(1 + 4*a)) / (2*a) = 2 / (1 + sqrt(1 + 4*a)) -/
noncomputable def leadingFactor (a : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 * a))

/-- The cubic approximation to Entry 7.4.1. -/
noncomputable def cubicApprox (a x : ℝ) : ℝ :=
  leadingFactor a * Real.exp (exponentPrefix a x)

/-- Right-hand approach to zero used by the source. -/
def atZeroPos : Filter ℝ :=
  nhdsWithin 0 (Set.Ioi 0)

end RNotes.PartI.Chapter07.Entry_7_4_1


