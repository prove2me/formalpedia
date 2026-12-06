-- Prove2me | Definitions.hex_2e.hex_fa.Def_RNotes_PartI_Chapter03_Entry_3_2_11
-- name    : RNotes_PartI_Chapter03_Entry_3_2_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:19:42.199196+00:00
-- url     : https://prove2.me/theorems/2efa73d7-0895-5aab-852e-3abfac1ace2c
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_11
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_11 of the rnote repository at 70aab5fc.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_a4.hex_f5.Def_RNotes_PartI_Chapter03_RRUnitBridge
import Definitions.hex_d3.hex_df.Def_RNotes_PartI_Chapter03_RRUnitBridgeProof
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.11

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 92
(one-based PDF page 102); lost notebook p. 365.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.11-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.11 (p. 365). If
        u := q^{1/5}/(1 + q/(1 + q²/(1 + q³/(1 + ⋯))))
    and
        v := q^{3/5}/(1 + q³/(1 + q⁶/(1 + q⁹/(1 + ⋯)))),
    then
        (v − u³)(1 + u v³) = 3u²v².

So `u = R(q)`, `v = R(q³)`.  Domain: real `0 < q < 1` (positive fractional
powers); `R` from `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits): residual ≤ 7.2e-42 at `q = 0.3, 0.07, 0.6`.
Verdict: TRUE.

## Reduction (Q16950, Q17630, Q17638)

The proof reduces to:
1. `RRUnitBridge`: the CF-to-product bridge (continuant argument) — PROVED (Q17630)
2. The product identity for `rrUnit`: degree-three theta-product identity (Q17638)

The degree-three identity is proved via multiplicative theta pairs and their
addition law, avoiding modular curve arguments.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_11

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter03.RRUnitBridge

/-- Entry 3.2.11. -/
theorem entry_3_2_11 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (R (q ^ 3) - R q ^ 3) * (1 + R q * R (q ^ 3) ^ 3) = 3 * R q ^ 2 * R (q ^ 3) ^ 2 := by
  exact entry_3_2_11_from_unit q hq0 hq1
    RNotes.PartI.Chapter03.RRUnitBridge.rrUnitBridge_proved
    (RNotes.PartI.Chapter03.RRDegreeThreeTheta.degreeThree_rrUnit q hq0 hq1)

end RNotes.PartI.Chapter03.Entry_3_2_11


