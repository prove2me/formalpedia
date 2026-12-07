-- Prove2me | Definitions.hex_fa.hex_03.Def_RNotes_PartI_Chapter03_Entry_3_2_12
-- name    : RNotes_PartI_Chapter03_Entry_3_2_12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:53:34.009537+00:00
-- url     : https://prove2.me/theorems/fa03bdb1-1b18-5977-808d-a1a7ffc26bb9
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_12
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_12` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_12 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_ac.hex_2d.Def_RNotes_PartI_Chapter03_RRSignedDegreeTwo

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.12

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 93
(one-based PDF page 103); lost notebook p. 365.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.12-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.12 (p. 365). If
        u := q^{1/5}/(1 + q/(1 + q²/(1 + q³/(1 + ⋯))))
    and
        v := q^{1/5}/(1 − q/(1 + q²/(1 − q³/(1 + ⋯)))),
    then
        uv(u − v)⁴ − u²v²(u − v)² + 2u³v³ + (u − v)(1 + u⁵v⁵) = 0.   (3.2.16)

So `u = R(q)` and `v = S(q)` of `RNotes.PartI.Chapter02.Basic`, whose
approximants are exactly `q^{1/5}/(1 − q/(1 + q²/(1 − ⋯)))` (real positive
`q^{1/5}`).  Domain: real `0 < q < 1`.

Numerical check (mpmath, 40 digits): residual ≤ 1.2e-41 at `q = 0.3, 0.07, 0.6`.
Verdict: TRUE.

Proof: Via the signed degree-two relation for R(q^2) and S(q), and polynomial
elimination. Uses RRSignedDegreeTwo.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_12

open RNotes.PartI.Chapter02

/-- Entry 3.2.12, (3.2.16). -/
theorem entry_3_2_12 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let u := R q
    let v := S q
    u * v * (u - v) ^ 4 - u ^ 2 * v ^ 2 * (u - v) ^ 2 + 2 * u ^ 3 * v ^ 3 +
      (u - v) * (1 + u ^ 5 * v ^ 5) = 0 :=
  _root_.entry_3_2_12 q hq0 hq1

end RNotes.PartI.Chapter03.Entry_3_2_12


