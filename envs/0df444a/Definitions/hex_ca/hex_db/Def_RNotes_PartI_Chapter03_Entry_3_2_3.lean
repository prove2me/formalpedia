-- Prove2me | Definitions.hex_ca.hex_db.Def_RNotes_PartI_Chapter03_Entry_3_2_3
-- name    : RNotes_PartI_Chapter03_Entry_3_2_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:09:01.509881+00:00
-- url     : https://prove2.me/theorems/cadbd345-f3da-5466-9d85-156a50232cb0
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_3
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_3 of the rnote repository at 70aab5fc.

import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_1e.hex_80.Def_RNotes_PartII_Chapter01_Entry_1_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.3

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 87
(one-based PDF page 97); lost notebook p. 363.
Candidates: `AB-LN-P1-C03-ENTRY-03.02.03-P01` (`G₁`), `...-P02` (`H₁`).

Verbatim (rendered page read by eye):

    Entry 3.2.3 (p. 363). With G₁(q) and H₁(q) defined by (3.1.4),
        G₁(q) = (q²;q⁴)_∞ / ((q;q⁵)_∞ (q⁴;q⁵)_∞)   and
        H₁(q) = (q²;q⁴)_∞ / ((q²;q⁵)_∞ (q³;q⁵)_∞).

with `G₁(q) = ∑ q^{n²}/(q⁴;q⁴)_n`, `H₁(q) = ∑ q^{n(n+2)}/(q⁴;q⁴)_n`, `|q| < 1`.

Numerical check (mpmath, 40 digits): residuals ≤ 1.2e-40 at
`q = 0.3, 0.2+0.35i, −0.5+0.1i`.  Verdict: TRUE.

Proof structure: by Entry 3.2.2 (proved) the entry is equivalent to Rogers'
identities (3.2.1) `G₁ = (q²;q⁴)_∞ G`, `H₁ = (q²;q⁴)_∞ H`
(printed page 87), which reduce to Part II Entry 1.5.1 (proved).
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_3

open RNotes.PartI.Chapter03
open RNotes.PartII.Chapter01.Entry_1_5_1

private theorem entry323_norm_sq (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private theorem entry323_norm_four (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 4‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

/-- Bridge between the two audited finite Euler product notations. -/
private theorem entry323_finite_euler (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q n =
      RNotes.Upstream.finiteQPochhammer q n := by
  simp only [RNotes.Upstream.finiteQPoch,
    RNotes.Upstream.finiteQPochhammer,
    RNotesQseries.qPoch_q_eq_qPochhammer]

private theorem entry323_finite_split (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n =
        RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n := by
  have h := RNotes.finiteQPoch_mul_neg (q ^ 2) (q ^ 2) n
  simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using h

private theorem entry323_left_G (q : ℂ) :
    leftSeries 1 q = G q := by
  unfold leftSeries G
  apply tsum_congr
  intro n
  simp only [leftTerm, one_pow, one_mul,
    entry323_finite_euler, pow_two]

private theorem entry323_left_H (q : ℂ) :
    leftSeries q q = H q := by
  unfold leftSeries H
  apply tsum_congr
  intro n
  simp only [leftTerm, entry323_finite_euler]
  rw [← pow_add, show n + n ^ 2 = n * (n + 1) by ring]

private theorem entry323_first_G1 (q : ℂ) :
    firstLiteralSeries 1 q = G1 q := by
  unfold firstLiteralSeries G1
  apply tsum_congr
  intro n
  simp only [firstLiteralTerm, one_pow, one_mul, neg_mul]
  rw [entry323_finite_split,
    show n ^ 2 = n * n by ring]

private theorem entry323_second_H1 (q : ℂ) :
    secondLiteralSeries q q = H1 q := by
  unfold secondLiteralSeries H1
  apply tsum_congr
  intro n
  simp only [secondLiteralTerm]
  rw [show -q * q = -(q ^ 2) by ring,
    entry323_finite_split]
  rw [← pow_add,
    show n + (n ^ 2 + n) = n * (n + 2) by ring]

/-- Both specializations use the same nonsingular finite denominator. -/
private theorem entry323_signed_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n ≠ 0 := by
  have hq2 := entry323_norm_sq q hq
  exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one
    (-(q ^ 2)) (q ^ 2) (by simpa only [norm_neg] using hq2) hq2 n

/-- The signed Euler product cancels the even/odd quotient. -/
private theorem entry323_factor (q : ℂ) (hq : ‖q‖ < 1) :
    poch (q ^ 2) (q ^ 4) * poch (-(q ^ 2)) (q ^ 2) = 1 := by
  have hq2 := entry323_norm_sq q hq
  have hq4 := entry323_norm_four q hq
  have hsplit := RNotes.qPochhammerInfinity_even_odd
    (q ^ 2) (q ^ 2) hq2
  have hmul := RNotes.qPochhammerInfinity_mul_neg
    (q ^ 2) (q ^ 2) hq2
  have hpow : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hpow' : q ^ 2 * q ^ 2 = q ^ 4 := by ring
  simp only [hpow, hpow'] at hsplit
  simp only [hpow] at hmul
  rw [hsplit] at hmul
  have hne := RNotes.eulerPochhammerInfinity_ne_zero (q ^ 4) hq4
  have hz :
      (poch (q ^ 2) (q ^ 4) * poch (-(q ^ 2)) (q ^ 2) - 1) *
        poch (q ^ 4) (q ^ 4) = 0 := by
    change
      (RNotes.qPochhammerInfinity (q ^ 2) (q ^ 4) *
        RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 2) - 1) *
          RNotes.qPochhammerInfinity (q ^ 4) (q ^ 4) = 0
    linear_combination hmul
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)

/-- Rogers' identity (3.2.1), first half. -/
theorem rogers_G1 (q : ℂ) (hq : ‖q‖ < 1) :
    G1 q = poch (q ^ 2) (q ^ 4) * G q := by
  have hden : FirstDenominatorAdmissible (1 : ℂ) q := by
    intro n
    simpa only [neg_one_mul] using entry323_signed_ne_zero q hq n
  have hc := correctedIdentity (1 : ℂ) q hq
  change leftSeries 1 q = extendedFirstSeries 1 q ∧
    extendedFirstSeries 1 q = extendedSecondSeries 1 q at hc
  have hp := firstProduct_mul_literalSeries (1 : ℂ) q hq hden
  have hG : G q = poch (-(q ^ 2)) (q ^ 2) * G1 q := by
    simpa only [entry323_left_G, entry323_first_G1, neg_one_mul] using
      hc.1.trans hp.symm
  rw [hG, ← mul_assoc, entry323_factor q hq, one_mul]

/-- Rogers' identity (3.2.1), second half. -/
theorem rogers_H1 (q : ℂ) (hq : ‖q‖ < 1) :
    H1 q = poch (q ^ 2) (q ^ 4) * H q := by
  have hden : SecondDenominatorAdmissible q q := by
    intro n
    rw [show -q * q = -(q ^ 2) by ring]
    exact entry323_signed_ne_zero q hq n
  have hc := correctedIdentity q q hq
  change leftSeries q q = extendedFirstSeries q q ∧
    extendedFirstSeries q q = extendedSecondSeries q q at hc
  have hp := secondProduct_mul_literalSeries q q hq hden
  have hH : H q = poch (-(q ^ 2)) (q ^ 2) * H1 q := by
    simpa only [entry323_left_H, entry323_second_H1,
      show -q * q = -(q ^ 2) by ring] using
      (hc.1.trans hc.2).trans hp.symm
  rw [hH, ← mul_assoc, entry323_factor q hq, one_mul]

/-- Entry 3.2.3, first identity. -/
theorem entry_3_2_3_G1 (q : ℂ) (hq : ‖q‖ < 1) :
    G1 q = poch (q ^ 2) (q ^ 4) / (poch q (q ^ 5) * poch (q ^ 4) (q ^ 5)) := by
  rw [rogers_G1 q hq, Entry_3_2_2.entry_3_2_2_G q hq, mul_one_div]

/-- Entry 3.2.3, second identity. -/
theorem entry_3_2_3_H1 (q : ℂ) (hq : ‖q‖ < 1) :
    H1 q = poch (q ^ 2) (q ^ 4) / (poch (q ^ 2) (q ^ 5) * poch (q ^ 3) (q ^ 5)) := by
  rw [rogers_H1 q hq, Entry_3_2_2.entry_3_2_2_H q hq, mul_one_div]

end RNotes.PartI.Chapter03.Entry_3_2_3


