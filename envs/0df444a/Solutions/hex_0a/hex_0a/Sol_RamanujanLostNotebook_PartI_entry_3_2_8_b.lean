-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_8_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:21:33.394835+00:00
-- url     : https://prove2.me/submissions/c1236068-0499-4305-b83b-64e1b0c3029c

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_83.hex_73.Def_RNotes_PartI_Chapter03_Entry_3_2_8
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_8_b`

Title: Reciprocal radical expression b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.8, p. 89, eq. (3.2.5).
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_8.entry_3_2_8`, second conjunct (with `Entry_3_2_8.v`; right side `(1 + √5)/2 + R (q ^ 5)`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `ch03RRReal q = Real.rpow q (1/5) * (ch03RRF q).re` versus rnote real `RNotes.PartI.Chapter02.R q` (`limUnder` of `rrApprox q`). Link: `RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_ofReal`, `RRConvergentBridge.rrApprox_tendsto_real_H_div_G`, or `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` with `RRThetaBridge.F_eq_rrUnitC`. Here at `q ^ 5`.
Difference: node uses `(eulerF (x : ℂ)).re` (complex product, real part); rnote uses real `RNotes.PartI.Chapter02.f (-x) = qPochR x x`. Cast via `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast`.
Difference: extra conjunct `1 + (√5 - 1)/2 * (√(v^2 + 1) - v) ≠ 0`, not in rnote; it follows from the identity because the right side is positive.
Difference: extra conjuncts `ch03RRConverges (q ^ 5)` (stated twice), `f(-q)^6 ≠ 0`, `f(-q) ≠ 0`, three `Multipliable` facts.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)

-- The platform's initial numerator pair (0,1) has one fewer
-- effective partial numerator than its initial denominator pair (1,1).
private lemma p328b_state (z : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => z^k) (n+1) =
      ((K z 0 (n+1), K z 0 (n+2)), (K z 1 n, K z 1 (n+1))) := by
  induction n with
  | zero =>
    norm_num [ch03Continuants, K_step]
  | succ n ih =>
    change
      (let s := ch03Continuants (fun k : ℕ => z^k) (n+1)
       ((s.1.2, s.1.2 + z^(n+2)*s.1.1),
        (s.2.2, s.2.2 + z^(n+2)*s.2.1))) =
      ((K z 0 (n+2), K z 0 (n+3)), (K z 1 (n+1), K z 1 (n+2)))
    have ha : K z 0 (n+3) =
        K z 0 (n+2) + z^(n+2)*K z 0 (n+1) := by
      simpa only [Nat.zero_add, show n+1+2=n+3 by omega,
        show n+1+1=n+2 by omega] using K_step z 0 (n+1)
    have hb : K z 1 (n+2) =
        K z 1 (n+1) + z^(n+2)*K z 1 n := by
      simpa only [show 1+n+1=n+2 by omega] using K_step z 1 n
    simp only [ih, ha, hb]

private lemma p328b_convergent (z : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => z^k) n =
      rrPolyH z n / rrPoly z (n+1) := by
  rw [← K_eq_rrPolyH, ← K_eq_rrPoly]
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants]
  | succ n =>
    change (ch03Continuants (fun k : ℕ => z^k) (n+1)).2.2 /
        (ch03Continuants (fun k : ℕ => z^k) (n+1)).1.2 =
      K z 1 (n+1) / K z 0 (n+2)
    rw [p328b_state]

private lemma p328b_rr (z : ℂ) (hz : ‖z‖ < 1) :
    ch03RRConverges z ∧ ch03RRF z = H z / G z := by
  classical
  have he : ch03Convergent (fun k : ℕ => z^k) =
      (fun n : ℕ => rrPolyH z n / rrPoly z (n+1)) :=
    funext (p328b_convergent z)
  have ht : Tendsto (ch03Convergent (fun k : ℕ => z^k)) atTop
      (nhds (H z / G z)) := by
    rw [he]
    exact schur_quotient_tendsto z hz
  have hex : ∃ w : ℂ, Tendsto (ch03Convergent (fun k : ℕ => z^k))
      atTop (nhds w) := ⟨H z / G z, ht⟩
  have hsel : ch03RRF z = H z / G z := by
    unfold ch03RRF ch03SequenceValue
    rw [dif_pos hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) ht
  refine ⟨?_, hsel⟩
  unfold ch03RRConverges
  rw [hsel]
  exact ht

private lemma p328b_real (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    ch03RRConverges (x : ℂ) ∧
      RNotes.PartI.Chapter02.R x = ch03RRReal x := by
  have hc : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] using hx1
  obtain ⟨hconv, hF⟩ := p328b_rr (x : ℂ) hc
  refine ⟨hconv, ?_⟩
  unfold ch03RRReal
  rw [hF]
  simpa only [Real.rpow_eq_pow] using
    (RNotes.PartI.Chapter02.R_eq_of_tendsto
      (rrApprox_tendsto_real_H_div_G x hx hx1))

private lemma p328b_euler (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (eulerF (x : ℂ)).re = RNotes.PartI.Chapter02.f (-x) := by
  have ha : |x| < 1 := by simpa only [abs_of_pos hx] using hx1
  have hc := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x x ha
  change (RNotes.PartI.Chapter02.qPochR x x : ℂ) = eulerF (x : ℂ) at hc
  rw [← hc, Complex.ofReal_re, RNotes.PartI.Chapter02.f_neg]

private lemma p328b_multipliable (z : ℂ) (hz : ‖z‖ < 1) :
    Multipliable (fun k : ℕ => 1-z*z^k) := by
  have hp : HasProd (RNotes.qPochhammerFactor z z)
      (RNotes.qPochhammerInfinity z z) :=
    RNotes.qPochhammer_converges z z hz
  have hf : RNotes.qPochhammerFactor z z = (fun k : ℕ => 1-z*z^k) := rfl
  rw [← hf]
  exact hp.multipliable

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
  let u : ℝ := (11 + 125 * q * (eulerF ((q : ℂ) ^ 5)).re ^ 6 / (eulerF (q : ℂ)).re ^ 6) / 2
  let v : ℝ := (1 + 5 * q * (eulerF ((q : ℂ) ^ 25)).re / (eulerF (q : ℂ)).re) / 2
  (ch03RRConverges ((q : ℂ) ^ 5)) ∧
  ((((eulerF (q : ℂ))).re ^ 6) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 5) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k)) ∧
  (((eulerF (q : ℂ))).re ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 25) * ((q : ℂ) ^ 25) ^ k)) ∧
  ((1 + ((((Real.sqrt 5) - 1) / 2) * ((Real.sqrt ((v ^ 2) + 1)) - v))) ≠ 0) ∧
  (ch03RRConverges ((q ^ 5) : ℂ)) ∧
  (Real.sqrt 5 / (1 + (Real.sqrt 5 - 1) / 2 * (Real.sqrt (v ^ 2 + 1) - v)) = (1 + Real.sqrt 5) / 2 + ch03RRReal (q ^ 5)) := by
  dsimp only
  have h5 : 0 < q^5 := pow_pos hq _
  have h51 : q^5 < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  have h25 : 0 < q^25 := pow_pos hq _
  have h251 : q^25 < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  have hc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hc5 : ‖(q : ℂ)^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hc (by decide)
  have hc25 : ‖(q : ℂ)^25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hc (by decide)
  obtain ⟨hconv, hR⟩ := p328b_real (q^5) h5 h51
  have hconv5 : ch03RRConverges ((q : ℂ)^5) := by
    simpa only [Complex.ofReal_pow] using hconv
  have hE := p328b_euler q hq hq1
  have hE25 : (eulerF ((q : ℂ)^25)).re =
      RNotes.PartI.Chapter02.f (-(q^25)) := by
    simpa only [Complex.ofReal_pow] using p328b_euler (q^25) h25 h251
  have hEn : (eulerF (q : ℂ)).re ≠ 0 := by
    rw [hE, RNotes.PartI.Chapter02.f_neg]
    have ha : |q| < 1 := by simpa only [abs_of_pos hq] using hq1
    exact RNotes.PartI.Chapter02.qPochR_ne_zero q q ha ha
  have hv : (1 + 5*q*(eulerF ((q : ℂ)^25)).re /
      (eulerF (q : ℂ)).re)/2 =
      RNotes.PartI.Chapter03.Entry_3_2_8.v q := by
    rw [hE25, hE]
    rfl
  rw [hv]
  have hid := (RNotes.PartI.Chapter03.Entry_3_2_8.entry_3_2_8 q hq hq1).2
  have hden : 1 + (Real.sqrt 5 - 1) / 2 *
      (Real.sqrt ((RNotes.PartI.Chapter03.Entry_3_2_8.v q)^2 + 1) -
        RNotes.PartI.Chapter03.Entry_3_2_8.v q) ≠ 0 := by
    intro hzero
    rw [hzero, div_zero] at hid
    have hpos := RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^5) h5 h51
    linarith only [hid, hpos, Real.sqrt_nonneg (5:ℝ)]
  rw [hR] at hid
  refine ⟨hconv5, pow_ne_zero 6 hEn, p328b_multipliable _ hc5,
    p328b_multipliable _ hc, hEn, p328b_multipliable _ hc25, hden, ?_, hid⟩
  simpa only [Complex.ofReal_pow] using hconv
