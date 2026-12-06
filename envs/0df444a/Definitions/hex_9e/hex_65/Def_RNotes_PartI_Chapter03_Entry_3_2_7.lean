-- Prove2me | Definitions.hex_9e.hex_65.Def_RNotes_PartI_Chapter03_Entry_3_2_7
-- name    : RNotes_PartI_Chapter03_Entry_3_2_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:08:19.110604+00:00
-- url     : https://prove2.me/theorems/9e65ab39-e3c6-5460-9c78-77a0318309d8
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_7
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_7 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_ce.hex_87.Def_RNotes_PartI_Chapter03_Entry_3_2_15
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.7

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 89
(one-based PDF page 99); lost notebook p. 364.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.07-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.7 (p. 364). If
        2u := 11 + f⁶(−q)/(q f⁶(−q⁵))
    and
        2v := 1 + f(−q^{1/5})/(q^{1/5} f(−q⁵)),
    then
        ⁵√(√(u² + 1) − u) = √(v² + 1) − v = R(q).

Notation: `R` is (3.1.1) = (2.1.1), `f(−q) = (q;q)_∞` (3.1.5).  We reuse the
real-variable definitions of `RNotes.PartI.Chapter02.Basic` (`R` as the limit
of the approximants, `f x = (−x;−x)_∞`, so `f (-q) = (q;q)_∞`).

Domain: the radicals `⁵√`, `√` and `q^{1/5}` are only unambiguous for real
`0 < q < 1`, where every quantity is real and `√(u²+1) − u > 0`; the entry is
formalised there with the real (positive) roots.  This is a domain choice
(the book gives none for this entry).

Numerical check (mpmath, 40 digits, 800-factor products, cf depth 500):
both residuals ≤ 8e-41 at `q = 0.3, 0.07, 0.6`.  Verdict: TRUE.

Proof: Transport from Entry 3.2.15 using RRThetaBridge.R_eq_P5. The definitions
of u and v here match Entry_3_2_15.u and Entry_3_2_15.vCorrected up to f_neg.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_7

open RNotes.PartI.Chapter02

/-- `u` of Entry 3.2.7: `2u = 11 + f⁶(−q)/(q f⁶(−q⁵))`. -/
noncomputable def u (q : ℝ) : ℝ :=
  (11 + f (-q) ^ 6 / (q * f (-q ^ 5) ^ 6)) / 2

/-- `v` of Entry 3.2.7: `2v = 1 + f(−q^{1/5})/(q^{1/5} f(−q⁵))`. -/
noncomputable def v (q : ℝ) : ℝ :=
  (1 + f (-q ^ ((1 : ℝ) / 5)) / (q ^ ((1 : ℝ) / 5) * f (-q ^ 5))) / 2

/-- Entry 3.2.7. -/
theorem entry_3_2_7 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.sqrt (u q ^ 2 + 1) - u q) ^ ((1 : ℝ) / 5) = R q ∧
      Real.sqrt (v q ^ 2 + 1) - v q = R q := by
  have hu : u q = Entry_3_2_15.u q := by
    simp only [u, Entry_3_2_15.u, f_neg]
  have hv : v q = Entry_3_2_15.vCorrected q := by
    simp only [v, Entry_3_2_15.vCorrected, f_neg]
  have hR : Entry_3_2_15.rhs q = R q := by
    rw [RRThetaBridge.R_eq_P5 q hq0 hq1]
    unfold Entry_3_2_15.rhs
    ring
  constructor
  · rw [hu, ← hR]
    exact Entry_3_2_15.entry_3_2_15_u q hq0 hq1
  · rw [hv, ← hR]
    exact Entry_3_2_15.entry_3_2_15_v_corrected q hq0 hq1

end RNotes.PartI.Chapter03.Entry_3_2_7


