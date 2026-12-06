-- Prove2me | Definitions.hex_41.hex_33.Def_RNotes_PartI_Chapter03_Entry_3_2_13
-- name    : RNotes_PartI_Chapter03_Entry_3_2_13
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:18:37.525089+00:00
-- url     : https://prove2.me/theorems/4133fa87-4c2b-550a-8164-4c5cab711adf
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_13
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_13` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_13 of the rnote repository at 70aab5fc.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Definitions.hex_91.hex_2e.Def_RNotes_PartI_Chapter03_RRDegreeFourAlgebra
import Definitions.hex_a2.hex_7c.Def_RNotes_PartI_Chapter02_RRRealConvergence

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.13

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 93
(one-based PDF page 103); lost notebook p. 365.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.13-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.13 (p. 365). If
        u := q^{1/5}/(1 + q/(1 + q²/(1 + q³/(1 + ⋯))))
    and
        v := q^{4/5}/(1 + q⁴/(1 + q⁸/(1 + q¹²/(1 + ⋯)))),
    then
        (u⁵ + v⁵)(uv − 1) + u⁵v⁵ + uv = 5u²v²(uv − 1)².

So `u = R(q)`, `v = R(q⁴)`.  Domain: real `0 < q < 1`; `R` from
`RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits): residual ≤ 1.2e-41 at `q = 0.3, 0.07, 0.6`.
Verdict: TRUE.

Proof: Via the degree-four algebraic identity from RRDegreeFourAlgebra.
Using Entry 3.2.10(a) at q and q², we get the degree-two relations for
x = R(q), y = R(q²), z = R(q⁴). The degree-four relation follows by
polynomial elimination.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_13

open RNotes.PartI.Chapter02

/-- Entry 3.2.13. -/
theorem entry_3_2_13 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let u := R q
    let v := R (q ^ 4)
    (u ^ 5 + v ^ 5) * (u * v - 1) + u ^ 5 * v ^ 5 + u * v = 5 * u ^ 2 * v ^ 2 * (u * v - 1) ^ 2 := by
  let x := R q
  let y := R (q ^ 2)
  let z := R (q ^ 4)
  have hq2p : 0 < q ^ 2 := pow_pos hq0 _
  have hq2l : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq4p : 0 < q ^ 4 := pow_pos hq0 _
  have hq4l : q ^ 4 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hx : 0 < x := (RRRealConvergence.rrApprox_tendsto_R q hq0 hq1).2
  have hy : 0 < y := (RRRealConvergence.rrApprox_tendsto_R (q ^ 2) hq2p hq2l).2
  have hz : 0 < z := (RRRealConvergence.rrApprox_tendsto_R (q ^ 4) hq4p hq4l).2
  have h1 := Entry_3_2_10.entry_3_2_10_a q hq0 hq1
  have h2 := Entry_3_2_10.entry_3_2_10_a (q ^ 2) hq2p hq2l
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  have hd1 : y + x ^ 2 ≠ 0 := by dsimp [x, y]; positivity
  have hd2 : z + y ^ 2 ≠ 0 := by dsimp [z, y]; positivity
  have hf : y - x ^ 2 = x * y ^ 2 * (y + x ^ 2) := by
    dsimp [x, y] at *
    have hh := (div_eq_iff hd1).mp h1
    simpa only [mul_assoc] using hh
  have hg : z - y ^ 2 = y * z ^ 2 * (z + y ^ 2) := by
    dsimp [z, y] at *
    have hh := (div_eq_iff hd2).mp h2
    simpa only [mul_assoc] using hh
  exact RRDegreeFourAlgebra.degree_four_algebra x y z hx hz hf hg

end RNotes.PartI.Chapter03.Entry_3_2_13


