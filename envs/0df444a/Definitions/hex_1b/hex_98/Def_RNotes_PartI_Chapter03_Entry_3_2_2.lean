-- Prove2me | Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
-- name    : RNotes_PartI_Chapter03_Entry_3_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:08:14.623761+00:00
-- url     : https://prove2.me/theorems/1b981d0d-46f4-528b-adba-f2e81de47eb4
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_2 of the rnote repository at 70aab5fc.

import Definitions.hex_c2.hex_59.Def_RNotes_PartI_Chapter03_Basic
import Definitions.hex_75.hex_0e.Def_RNotes_Upstream_RogersRamanujanSecond

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.2 (Rogers--Ramanujan identities)

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 87
(one-based PDF page 97); lost notebook p. 347.
Candidates: `AB-LN-P1-C03-ENTRY-03.02.02-P01` (first identity),
`AB-LN-P1-C03-ENTRY-03.02.02-P02` (second identity).

Verbatim (rendered page read by eye):

    Entry 3.2.2 (Rogers–Ramanujan Identities; p. 347). If G(q) and H(q) are
    defined by (3.1.3), then
        G(q) = 1/((q;q⁵)_∞ (q⁴;q⁵)_∞)   and   H(q) = 1/((q²;q⁵)_∞ (q³;q⁵)_∞).

with `G(q) = ∑ q^{n²}/(q;q)_n`, `H(q) = ∑ q^{n(n+1)}/(q;q)_n`, `|q| < 1`.

Numerical check (mpmath, 40 digits, 600-factor products): residuals ≤ 7e-41 at
`q = 0.3, 0.2+0.35i, −0.5+0.1i`.  Verdict: TRUE.

Proof: the audited upstream Rogers--Ramanujan identities
(`RNotes.Upstream.rogersRamanujan_first/second`), plus the trivial case `q = 0`.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_2

open RNotes.PartI.Chapter03

lemma G_zero : G 0 = 1 := by
  unfold G
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

lemma H_zero : H 0 = 1 := by
  unfold H
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

lemma G_eq_upstream (q : ℂ) : G q = RNotes.Upstream.rogersRamanujanFirstSeries q := by
  rw [RNotes.Upstream.rogersRamanujanFirstSeries_eq_tsum]
  rfl

lemma H_eq_upstream (q : ℂ) : H q = RNotes.Upstream.rogersRamanujanSecondSeries q := by
  rw [RNotes.Upstream.rogersRamanujanSecondSeries_eq_tsum]
  unfold H
  apply tsum_congr
  intro n
  congr 2
  ring

/-- Entry 3.2.2, first Rogers--Ramanujan identity. -/
theorem entry_3_2_2_G (q : ℂ) (hq : ‖q‖ < 1) :
    G q = 1 / (poch q (q ^ 5) * poch (q ^ 4) (q ^ 5)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [G_zero]
    simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  · have h := RNotes.Upstream.rogersRamanujan_first q hq hq0
    rw [RNotes.Upstream.modFiveProduct_eq_qPochhammer,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer, pow_one] at h
    rw [G_eq_upstream]
    apply eq_one_div_of_mul_eq_one_left
    rw [← mul_assoc]
    exact h

/-- Entry 3.2.2, second Rogers--Ramanujan identity. -/
theorem entry_3_2_2_H (q : ℂ) (hq : ‖q‖ < 1) :
    H q = 1 / (poch (q ^ 2) (q ^ 5) * poch (q ^ 3) (q ^ 5)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [H_zero]
    simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  · have h := RNotes.Upstream.rogersRamanujan_second q hq hq0
    rw [RNotes.Upstream.modFiveProduct_eq_qPochhammer,
      RNotes.Upstream.modFiveProduct_eq_qPochhammer] at h
    rw [H_eq_upstream]
    apply eq_one_div_of_mul_eq_one_left
    rw [← mul_assoc]
    exact h

/-- Entry 3.2.2 (both identities). -/
theorem entry_3_2_2 (q : ℂ) (hq : ‖q‖ < 1) :
    G q = 1 / (poch q (q ^ 5) * poch (q ^ 4) (q ^ 5)) ∧
      H q = 1 / (poch (q ^ 2) (q ^ 5) * poch (q ^ 3) (q ^ 5)) :=
  ⟨entry_3_2_2_G q hq, entry_3_2_2_H q hq⟩

end RNotes.PartI.Chapter03.Entry_3_2_2


