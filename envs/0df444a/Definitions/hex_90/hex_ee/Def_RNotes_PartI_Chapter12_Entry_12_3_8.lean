-- Prove2me | Definitions.hex_90.hex_ee.Def_RNotes_PartI_Chapter12_Entry_12_3_8
-- name    : RNotes_PartI_Chapter12_Entry_12_3_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:18:37.924617+00:00
-- url     : https://prove2.me/theorems/90ee6dc0-a15d-523f-a97e-acbd89cfa794
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_8
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_8 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_17.hex_2d.Def_RNotes_PartI_Chapter12_Entry_12_3_7
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.8 (lost notebook p. 17)

Printed page 271, one-based PDF page 274, display (12.3.18).

Verbatim: *If `ψ(q)` is the theta function defined by (1.1.7) in Chapter 1,
then*
```text
 ∑_{n=0}^{∞} q^{n^2} / ((q^{1/6};q)_{n+1} (q^{5/6};q)_n)
   = 1/2 + q^{1/3}/2 ∑_{n=0}^{∞} q^{n^2+n} / (q^{1/2};q)_{n+1}^2 + ψ^2(q^{1/6}) / (2 (q)_∞).
```
Formalization of the fractional powers: `r` is any sixth root of `q`
(`r^6 = q`), and `q^{1/6}, q^{1/3}, q^{1/2}, q^{5/6}` are read as
`r, r^2, r^3, r^5`.  Every term is then a function of `r` alone, so the
identity does not depend on the choice of root.  Hypothesis `|q| < 1`.

Numerical check (mpmath, 40 digits, 3 points r): residuals `< 7e-41`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_8

open RNotes RNotes.PartI.Chapter12.PF

private theorem e1238_psi_product (r : ℂ) (hr : ‖r‖ < 1) :
    ramPsi r = pinf (r ^ 2) (r ^ 2) * pinf (-r) r := by
  have heq : ramPsi r = RNotes.PartII.Chapter01.Entry_1_6_6.psi r := by
    unfold ramPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    apply tsum_congr
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
    have hn : n * (n + 1) / 2 = RNotesQseries.triangular n := by
      rw [← RNotesQseries.two_mul_triangular n] <;> omega
    rw [hn]
  rw [heq]
  exact RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct r hr

/-- Entry 12.3.8, (12.3.18), with `r = q^{1/6}`. -/
theorem entry_12_3_8 (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 6 = q) :
    (∑' n : ℕ, q ^ (n ^ 2) / (poch r q (n + 1) * poch (r ^ 5) q n)) =
      1 / 2 + r ^ 2 / 2 * (∑' n : ℕ, q ^ (n ^ 2 + n) / poch (r ^ 3) q (n + 1) ^ 2) +
        ramPsi r ^ 2 / (2 * pinf q q) := by
  subst q
  by_cases hz : r = 0
  · subst r
    have hS : (∑' n : ℕ, (0 : ℂ) ^ (n ^ 2) /
        (poch 0 0 (n + 1) * poch 0 0 n)) = 1 := by
      rw [tsum_eq_single 0]
      · norm_num [poch, Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero]
      · intro n hn
        rw [zero_pow (pow_ne_zero 2 hn), zero_div]
    have he : pinf (0 : ℂ) 0 = 1 := by
      simp [pinf, qPochhammerInfinity, qPochhammerFactor]
    have hpsi : ramPsi 0 = 1 := by
      have h := e1238_psi_product 0 (by norm_num)
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, he, mul_one] using h
    simp only [zero_pow (by decide : (6 : ℕ) ≠ 0),
      zero_pow (by decide : (5 : ℕ) ≠ 0),
      zero_pow (by decide : (3 : ℕ) ≠ 0),
      zero_pow (by decide : (2 : ℕ) ≠ 0), hS, hpsi, he,
      zero_div, zero_mul, add_zero, one_pow, mul_one] <;> norm_num
  have hr6 : ‖r‖ ^ 6 < 1 := by
    rw [← norm_pow]
    exact hq
  have hrD : ‖r‖ < 1 := by
    by_contra! h
    have h' : (1 : ℝ) ^ (6 : ℕ) ≤ ‖r‖ ^ (6 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h 6
    norm_num at h'
    exact (not_le_of_gt hr6) h'
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hrD (by decide)
  have hd : RNotes.PartI.Chapter12.Entry_12_3_7.Domain r (-1) := by
    refine ⟨hrD, hz, by norm_num, ?_⟩
    intro k hk
    have hp : r ^ (2 * k + 1) = r ^ (0 : ℤ) := by
      rw [zpow_zero]
      simpa only [neg_inj] using hk.symm
    have hn : ‖r‖ ^ (2 * k + 1) = ‖r‖ ^ (0 : ℤ) := by
      rw [← norm_zpow, ← norm_zpow, hp]
    have hk' := zpow_right_injective₀ (norm_pos_iff.mpr hz) (ne_of_lt hrD) hn
    omega
  have h13 := RNotes.PartI.Chapter12.Entry_12_3_7.identity_12_3_13 r (-1) hd
  have h7 := RNotes.PartI.Chapter12.Entry_12_3_7.entry_12_3_7 r (-1) hd
  simp only [neg_one_mul, div_neg, div_one, neg_neg, sub_neg_eq_add] at h13 h7
  have hpsi := e1238_psi_product r hrD
  have hsplit : pinf r r = pinf r (r ^ 2) * pinf (r ^ 2) (r ^ 2) := by
    simpa only [show r * r = r ^ 2 by ring] using
      qPochhammerInfinity_even_odd r r hrD
  have hsign := qPochhammerInfinity_mul_neg r r hrD
  have hpsiMul : ramPsi r * pinf r (r ^ 2) = pinf (r ^ 2) (r ^ 2) := by
    calc
      _ = pinf r r * pinf (-r) r := by rw [hpsi, hsplit] <;> ring
      _ = _ := hsign
  have hP : pinf r (r ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one r (r ^ 2) hrD hr2
  have hE : pinf (r ^ 6) (r ^ 6) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (r ^ 6) hq
  have hprod :
      pinf (r ^ 2) (r ^ 2) ^ 2 /
        (pinf (r ^ 6) (r ^ 6) * pinf r (r ^ 2) * pinf r (r ^ 2)) =
      ramPsi r ^ 2 / pinf (r ^ 6) (r ^ 6) := by
    rw [← hpsiMul]
    field_simp [hP, hE] <;> ring
  have hL :
      (∑' n : ℕ, (r ^ 6) ^ (n ^ 2) /
        (poch r (r ^ 6) (n + 1) * poch (r ^ 5) (r ^ 6) n)) =
      (∑' n : ℕ, r ^ (6 * n ^ 2) /
        (poch r (r ^ 6) (n + 1) * poch (r ^ 5) (r ^ 6) n)) := by
    apply tsum_congr
    intro n
    rw [← pow_mul r 6 (n ^ 2)]
  have hC :
      (∑' n : ℕ, r ^ (6 * n ^ 2 + 6 * n + 2) /
        (poch (r ^ 3) (r ^ 6) (n + 1) * poch (r ^ 3) (r ^ 6) (n + 1))) =
      r ^ 2 * (∑' n : ℕ, (r ^ 6) ^ (n ^ 2 + n) /
        poch (r ^ 3) (r ^ 6) (n + 1) ^ 2) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show 6 * n ^ 2 + 6 * n + 2 = 6 * (n ^ 2 + n) + 2 by ring,
      pow_add r (6 * (n ^ 2 + n)) 2, pow_mul r 6 (n ^ 2 + n),
      pow_two (poch (r ^ 3) (r ^ 6) (n + 1))]
    ring
  have hhalf : ramPsi r ^ 2 / (2 * pinf (r ^ 6) (r ^ 6)) =
      (1 / 2 : ℂ) * (ramPsi r ^ 2 / pinf (r ^ 6) (r ^ 6)) := by
    field_simp [hE] <;> ring
  rw [hC, hprod] at h7
  rw [hL, ← h13, hhalf]
  linear_combination (1 / 2 : ℂ) * h7

end RNotes.PartI.Chapter12.Entry_12_3_8


