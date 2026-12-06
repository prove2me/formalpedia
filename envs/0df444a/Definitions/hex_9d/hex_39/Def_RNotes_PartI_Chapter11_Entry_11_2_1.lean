-- Prove2me | Definitions.hex_9d.hex_39.Def_RNotes_PartI_Chapter11_Entry_11_2_1
-- name    : RNotes_PartI_Chapter11_Entry_11_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:58:42.597517+00:00
-- url     : https://prove2.me/theorems/9d3946c5-48dd-5283-b884-950eb66b2e31
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_2_1 of the rnote repository at 163a232e.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_11.hex_eb.Def_RNotes_PartII_Chapter01_Entry_1_5_2
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.2.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 252,
one-based PDF p. 256 (lost notebook p. 54).  `G`, `H` are the
Rogers--Ramanujan series (11.1.1)--(11.1.2), printed p. 251 / PDF p. 255.

Transcription (from the rendered page), for `|q| < 1`:

* (11.2.1)  `∑_{n≥0} q^{n^2} / (q)_{2n}       = G(q^4) / (q;q^2)_∞`
* (11.2.2)  `∑_{n≥0} q^{n^2+n} / (q)_{2n+1}   = H(-q)  / (q;q^2)_∞`
* (11.2.3)  `∑_{n≥0} q^{n^2+n} / (q)_{2n}     = G(-q)  / (q;q^2)_∞`
* (11.2.4)  `∑_{n≥0} q^{n^2+2n} / (q)_{2n+1}  = H(q^4) / (q;q^2)_∞`

The Lean propositions are `Entry_11_2_1.part01`--`part04` of
`RNotes.PartI.Chapter11.Statements` (which match the page exactly).

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i,
series truncated at 120 terms, products at 400 factors, implemented from the
Lean definitions): all four residuals `< 2e-40`.  Verdict: TRUE.

These are Slater's (98), (94), (92), (96); no Slater-list identity beyond the
two Rogers--Ramanujan identities themselves is available in
`qseries_formalization`, so the proofs are left open.
-/

namespace RNotes.PartI.Chapter11.Entry_11_2_1

open RNotes
open RNotes.PartII.Chapter01

local notation "FQ" => RNotes.Upstream.finiteQPoch

private theorem e1121_poch (a q : ℂ) (n : ℕ) :
    poch a q n = FQ a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem e1121_pow_disk (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private theorem e1121_even_prefix (q : ℂ) (n : ℕ) :
    poch q q (2 * n) =
      FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n := by
  rw [e1121_poch, RNotes.finiteQPoch_even_odd]
  rw [show q * q = q ^ 2 by ring]
  exact mul_comm _ _

private theorem e1121_odd_prefix (q : ℂ) (n : ℕ) :
    poch q q (2 * n + 1) =
      (1 - q) * (FQ (q ^ 2) (q ^ 2) n * FQ (q ^ 3) (q ^ 2) n) := by
  rw [e1121_poch, RNotes.finiteQPoch_succ_head,
    RNotes.finiteQPoch_even_odd]
  rw [show q * q = q ^ 2 by ring, show q ^ 2 * q = q ^ 3 by ring]

private theorem e1121_one_sub (q : ℂ) (hq : ‖q‖ < 1) :
    1 - q ≠ 0 := by
  intro h
  have he : q = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hq
  exact (lt_irrefl (1 : ℝ)) hq

private theorem e1121_odd_product (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q ^ 2) =
      (1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2) := by
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2)
    (e1121_pow_disk q hq 2 (by decide)) 1
  simpa only [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_zero, pow_zero, mul_one, one_mul,
    pow_one, show q * q ^ 2 = q ^ 3 by ring] using h

private theorem e1121_even_neg_pow (q : ℂ) (n : ℕ) :
    (-q) ^ (n ^ 2 + n) = q ^ (n ^ 2 + n) := by
  have he : Even (n ^ 2 + n) := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_mul_succ_self n
  exact he.neg_pow q

private theorem e1121_even_finish (q v : ℂ) (k : ℕ) (hq : ‖q‖ < 1)
    (h : v = qPochhammerInfinity q (q ^ 2) *
      (∑' n : ℕ, q ^ (n ^ 2 + k * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n))) :
    (∑' n : ℕ, q ^ (n ^ 2 + k * n) / poch q q (2 * n)) =
      v / qPochhammerInfinity q (q ^ 2) := by
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hp := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    q (q ^ 2) hq hq2
  apply (eq_div_iff hp).2
  calc
    (∑' n : ℕ, q ^ (n ^ 2 + k * n) / poch q q (2 * n)) *
        qPochhammerInfinity q (q ^ 2) =
      qPochhammerInfinity q (q ^ 2) *
        (∑' n : ℕ, q ^ (n ^ 2 + k * n) /
          (FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n)) := by
        simp only [e1121_even_prefix]
        apply mul_comm
    _ = v := h.symm

private theorem e1121_odd_finish (q v : ℂ) (k : ℕ) (hq : ‖q‖ < 1)
    (h : v = qPochhammerInfinity (q ^ 3) (q ^ 2) *
      (∑' n : ℕ, q ^ (n ^ 2 + k * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ (q ^ 3) (q ^ 2) n))) :
    (∑' n : ℕ, q ^ (n ^ 2 + k * n) / poch q q (2 * n + 1)) =
      v / qPochhammerInfinity q (q ^ 2) := by
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hp := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    q (q ^ 2) hq hq2
  have hf := e1121_one_sub q hq
  have hscale :
      (1 - q) * (∑' n : ℕ, q ^ (n ^ 2 + k * n) / poch q q (2 * n + 1)) =
        ∑' n : ℕ, q ^ (n ^ 2 + k * n) /
          (FQ (q ^ 2) (q ^ 2) n * FQ (q ^ 3) (q ^ 2) n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [e1121_odd_prefix]
    have halg (x a b : ℂ) (ha : a ≠ 0) :
        a * (x / (a * b)) = x / b := by
      by_cases hb : b = 0
      · simp [hb]
      · field_simp [ha, hb] <;> ring
    exact halg _ _ _ hf
  apply (eq_div_iff hp).2
  calc
    (∑' n : ℕ, q ^ (n ^ 2 + k * n) / poch q q (2 * n + 1)) *
        qPochhammerInfinity q (q ^ 2) =
      qPochhammerInfinity (q ^ 3) (q ^ 2) *
        ((1 - q) * (∑' n : ℕ, q ^ (n ^ 2 + k * n) /
          poch q q (2 * n + 1))) := by
          rw [e1121_odd_product q hq]
          ring
    _ = qPochhammerInfinity (q ^ 3) (q ^ 2) *
        (∑' n : ℕ, q ^ (n ^ 2 + k * n) /
          (FQ (q ^ 2) (q ^ 2) n * FQ (q ^ 3) (q ^ 2) n)) := by
          rw [hscale]
    _ = v := h.symm

/-- (11.2.1). -/
theorem entry_11_2_1_part01 (q : ℂ) : part01 q := by
  unfold part01
  intro hq
  change ‖q‖ < 1 at hq
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hd : Entry_1_5_2.DenominatorAdmissible 1 q := by
    unfold Entry_1_5_2.DenominatorAdmissible
    intro n
    simpa only [one_mul] using
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2 n
  have h := Entry_1_5_2.regularLocusIdentity 1 q hq hd
  unfold Entry_1_5_2.literalStatement at h
  have hL : Entry_1_5_2.leftSeries 1 q = G (q ^ 4) := by
    unfold Entry_1_5_2.leftSeries G
    apply tsum_congr
    intro n
    simp only [Entry_1_5_2.leftTerm, e1121_poch, one_pow, one_mul]
    rw [pow_mul q 4 (n ^ 2)]
  have hR : Entry_1_5_2.literalRightSeries 1 q =
      ∑' n : ℕ, q ^ (n ^ 2 + 0 * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n) := by
    unfold Entry_1_5_2.literalRightSeries
    apply tsum_congr
    intro n
    simp only [Entry_1_5_2.literalRightTerm, one_pow, one_mul, zero_mul, add_zero]
  rw [hL, hR, one_mul] at h
  simpa only [zero_mul, add_zero] using e1121_even_finish q (G (q ^ 4)) 0 hq h

/-- (11.2.2). -/
theorem entry_11_2_1_part02 (q : ℂ) : part02 q := by
  unfold part02
  intro hq
  change ‖q‖ < 1 at hq
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hq3 := e1121_pow_disk q hq 3 (by decide)
  have hneg : Entry_1_5_1.chapterDomain (-q) := by
    simpa only [Entry_1_5_1.chapterDomain, norm_neg] using hq
  have ha : -(-q) * (-q) ^ 2 = q ^ 3 := by ring
  have hb : -(-q) * (-q) = -(q ^ 2) := by ring
  have hd1 : Entry_1_5_1.FirstDenominatorAdmissible (-q) (-q) := by
    unfold Entry_1_5_1.FirstDenominatorAdmissible
    intro n
    rw [ha, neg_sq]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hq3 hq2 n
  have hd2 : Entry_1_5_1.SecondDenominatorAdmissible (-q) (-q) := by
    unfold Entry_1_5_1.SecondDenominatorAdmissible
    intro n
    rw [hb, neg_sq]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _
      (by simpa only [norm_neg] using hq2) hq2 n
  have h := Entry_1_5_1.regularLocusIdentity (-q) (-q) hneg hd1 hd2
  unfold Entry_1_5_1.literalStatement at h
  have hmain := h.1
  have hL : Entry_1_5_1.leftSeries (-q) (-q) = H (-q) := by
    unfold Entry_1_5_1.leftSeries H
    apply tsum_congr
    intro n
    simp only [Entry_1_5_1.leftTerm, e1121_poch, ← pow_add, Nat.add_comm n (n ^ 2)]
  have hR : Entry_1_5_1.firstLiteralSeries (-q) (-q) =
      ∑' n : ℕ, q ^ (n ^ 2 + 1 * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ (q ^ 3) (q ^ 2) n) := by
    unfold Entry_1_5_1.firstLiteralSeries
    apply tsum_congr
    intro n
    simp only [Entry_1_5_1.firstLiteralTerm, neg_sq, one_mul,
      ← pow_add, Nat.add_comm n (n ^ 2), e1121_even_neg_pow]
    rw [show -(-q) * q ^ 2 = q ^ 3 by ring]
  rw [hL, hR, ha, neg_sq] at hmain
  simpa only [one_mul] using e1121_odd_finish q (H (-q)) 1 hq hmain

/-- (11.2.3). -/
theorem entry_11_2_1_part03 (q : ℂ) : part03 q := by
  unfold part03
  intro hq
  change ‖q‖ < 1 at hq
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hneg : Entry_1_5_1.chapterDomain (-q) := by
    simpa only [Entry_1_5_1.chapterDomain, norm_neg] using hq
  have ha : -(1 : ℂ) * (-q) ^ 2 = -(q ^ 2) := by ring
  have hb : -(1 : ℂ) * (-q) = q := by ring
  have hd1 : Entry_1_5_1.FirstDenominatorAdmissible 1 (-q) := by
    unfold Entry_1_5_1.FirstDenominatorAdmissible
    intro n
    rw [ha, neg_sq]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _
      (by simpa only [norm_neg] using hq2) hq2 n
  have hd2 : Entry_1_5_1.SecondDenominatorAdmissible 1 (-q) := by
    unfold Entry_1_5_1.SecondDenominatorAdmissible
    intro n
    rw [hb, neg_sq]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hq hq2 n
  have h := Entry_1_5_1.regularLocusIdentity 1 (-q) hneg hd1 hd2
  unfold Entry_1_5_1.literalStatement at h
  have hmain := h.1.trans h.2
  have hL : Entry_1_5_1.leftSeries 1 (-q) = G (-q) := by
    unfold Entry_1_5_1.leftSeries G
    apply tsum_congr
    intro n
    simp only [Entry_1_5_1.leftTerm, e1121_poch, one_pow, one_mul]
  have hR : Entry_1_5_1.secondLiteralSeries 1 (-q) =
      ∑' n : ℕ, q ^ (n ^ 2 + 1 * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n) := by
    unfold Entry_1_5_1.secondLiteralSeries
    apply tsum_congr
    intro n
    simp only [Entry_1_5_1.secondLiteralTerm, hb, neg_sq, one_pow, one_mul,
      e1121_even_neg_pow]
  rw [hL, hR, hb, neg_sq] at hmain
  simpa only [one_mul] using e1121_even_finish q (G (-q)) 1 hq hmain

/-- (11.2.4). -/
theorem entry_11_2_1_part04 (q : ℂ) : part04 q := by
  unfold part04
  intro hq
  change ‖q‖ < 1 at hq
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hq3 := e1121_pow_disk q hq 3 (by decide)
  have ha : q ^ 2 * q = q ^ 3 := by ring
  have hd : Entry_1_5_2.DenominatorAdmissible (q ^ 2) q := by
    unfold Entry_1_5_2.DenominatorAdmissible
    intro n
    rw [ha]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hq3 hq2 n
  have h := Entry_1_5_2.regularLocusIdentity (q ^ 2) q hq hd
  unfold Entry_1_5_2.literalStatement at h
  have hL : Entry_1_5_2.leftSeries (q ^ 2) q = H (q ^ 4) := by
    unfold Entry_1_5_2.leftSeries H
    apply tsum_congr
    intro n
    simp only [Entry_1_5_2.leftTerm, e1121_poch]
    have he : (q ^ 2) ^ (2 * n) * q ^ (4 * n ^ 2) =
        (q ^ 4) ^ (n ^ 2 + n) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [he]
  have hR : Entry_1_5_2.literalRightSeries (q ^ 2) q =
      ∑' n : ℕ, q ^ (n ^ 2 + 2 * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ (q ^ 3) (q ^ 2) n) := by
    unfold Entry_1_5_2.literalRightSeries
    apply tsum_congr
    intro n
    simp only [Entry_1_5_2.literalRightTerm, ha, ← pow_mul, ← pow_add,
      Nat.add_comm (2 * n) (n ^ 2)]
  rw [hL, hR, ha] at h
  exact e1121_odd_finish q (H (q ^ 4)) 2 hq h

end RNotes.PartI.Chapter11.Entry_11_2_1


