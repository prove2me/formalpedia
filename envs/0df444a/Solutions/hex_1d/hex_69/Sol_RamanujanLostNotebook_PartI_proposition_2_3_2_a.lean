-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.proposition_2_3_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:42.772382+00:00
-- url     : https://prove2.me/submissions/54b4a5f8-7022-44c7-b345-6d0ddf52cc7a

import Definitions.hex_4c.hex_75.Def_RamanujanLostNotebook_PartI_ch02_ch02Aprime
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.proposition_2_3_2_a`

Title: Positive quadratic-root evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Proposition 2.3.2, p. 71.
Follows from: only in part, from `RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real`. Node: R(q)^5 = sqrt(c^2+1) - c, c = (A'^6+11)/2, q = exp(-2 pi sqrt n). rnote `T1RRAnalytic.rr_fifth_real`: 1/R(q)^5 - R(q)^5 - 11 = E q^6/(q E(q^5)^6) (and A'^6 = E q^6/(q E(q^5)^6)); the radical form follows from `RRRealQuinticConsequences.radical_inverse`. No single rnote theorem has the node's shape. Confidence medium-high.
Difference: rnote states the relation `1 / (R q)^5 - (R q)^5 - 11 = E q ^ 6 / (q * E (q^5) ^ 6)`; the solved radical form needs `RNotes.PartI.Chapter03.RRRealQuinticConsequences.radical_inverse` (2t = 1/x - x with x = R^5, t = (A'^6+11)/2)
Difference: node `Aprime^6 = exp(pi sqrt n) * (FReal(exp(-2 pi sqrt n)) / FReal(exp(-10 pi sqrt n)))^6` equals rnote `E q ^ 6 / (q * E (q^5)^6)` at q = exp(-2 pi sqrt n) (`q^(-1) = exp(2 pi sqrt n)`), differently written
Difference: node parametrises by n : ℚ, 0<n; rnote by real q in (0,1)
Difference: platform `ch02RReal` (real part of `r * rrH q / rrG q`) versus rnote `R q` (limUnder of `rrApprox q`); bridge `RRThetaBridge.R_eq_rrUnit` plus rrG/rrH agreement (unchecked)
Difference: extra conjuncts in the node: `rrG q ≠ 0`, `ch02FReal (...) ≠ 0`, `0 ≤ n`, radicand `≥ 0`
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) :
    let Aprime : ℝ := ch02Aprime ((n : ℝ));
    (rrG ((Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ)))) : ℂ))) ≠ 0 ∧
    (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧
    0 ≤ ((n : ℝ)) ∧
    0 ≤ ((((((Aprime ^ 6) + 11) / 2) * (((Aprime ^ 6) + 11) / 2)) + 1)) ∧
    (ch02RReal (Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ))))) ^ 5) =
      (Real.sqrt ((((((Aprime ^ 6) + 11) / 2) * (((Aprime ^ 6) + 11) / 2)) + 1)) - (((Aprime ^ 6) + 11) / 2)) := by
  let q : ℝ := Real.exp (-2 * Real.pi * Real.sqrt (n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hp := Real.pi_pos
    have hs := Real.sqrt_pos.2 hnR
    nlinarith only [mul_pos hp hs]
  have hq5 : q^5 = Real.exp (-10 * Real.pi * Real.sqrt (n : ℝ)) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq5' : q^5 = Real.exp (-10 * (Real.sqrt (n : ℝ) * Real.pi)) := by
    rw [hq5]
    congr 1
    ring
  have hnorm : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hP (j : ℕ) : qPoch (q : ℂ) (q : ℂ) j =
      RNotes.Upstream.finiteQPochhammer (q : ℂ) j := by
    induction j with
    | zero =>
        simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer]
    | succ j ih =>
        change (∏ k ∈ Finset.range (j + 1), (1 - (q : ℂ) * (q : ℂ) ^ k)) =
          RNotes.Upstream.finiteQPochhammer (q : ℂ) j * (1 - (q : ℂ) ^ (j + 1))
        rw [Finset.prod_range_succ]
        change qPoch (q : ℂ) (q : ℂ) j * (1 - (q : ℂ) * (q : ℂ) ^ j) = _
        rw [ih, pow_succ, mul_comm ((q : ℂ) ^ j) (q : ℂ)]
  have hG : rrG (q : ℂ) = RNotes.PartI.Chapter03.G (q : ℂ) := by
    unfold rrG RNotes.PartI.Chapter03.G
    apply tsum_congr
    intro j
    rw [hP, pow_two]
  have hH : rrH (q : ℂ) = RNotes.PartI.Chapter03.H (q : ℂ) := by
    unfold rrH RNotes.PartI.Chapter03.H
    apply tsum_congr
    intro j
    rw [hP, show j^2+j=j*(j+1) by ring]
  have hR : ch02RReal q = RNotes.PartI.Chapter02.R q := by
    have ht := RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_tendsto_real_H_div_G q hq0 hq1
    rw [RNotes.PartI.Chapter02.R_eq_of_tendsto ht]
    unfold ch02RReal ch02R
    rw [hG, hH, mul_div_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Real.rpow_eq_pow]
  have hE (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
      ch02FReal x = RNotes.PartI.Chapter02.T1RRAnalytic.E x := by
    have hc := RNotes.PartI.Chapter02.T1RRAnalytic.E_cast x hx hx1
    have he : eulerF (x : ℂ) = RNotes.eulerFunction (x : ℂ) := by
      unfold eulerF qPochInf RNotes.eulerFunction RNotes.qPochhammerInfinity
      rfl
    unfold ch02FReal
    rw [he, ← hc, Complex.ofReal_re]
  have h5pos := RNotes.PartI.Chapter02.T1RRAnalytic.E_pos (q^5)
    (pow_pos hq0 5) (pow_lt_one₀ hq0.le hq1 (by decide))
  have hEq := hE q hq0 hq1
  have hEq5 := hE (q^5) (pow_pos hq0 5) (pow_lt_one₀ hq0.le hq1 (by decide))
  have hExp : Real.exp (Real.pi * Real.sqrt (n : ℝ) / 3)^6 * q = 1 := by
    dsimp [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    rw [← Real.exp_zero]
    congr 1 <;> push_cast <;> ring
  have hA : ch02Aprime (n : ℝ)^6 =
      RNotes.PartI.Chapter02.T1RRAnalytic.E q ^ 6 /
        (q * RNotes.PartI.Chapter02.T1RRAnalytic.E (q^5)^6) := by
    unfold ch02Aprime
    change (Real.exp (Real.pi * Real.sqrt (n : ℝ)/3) * ch02FReal q /
      ch02FReal (Real.exp (-10 * Real.pi * Real.sqrt (n : ℝ))))^6 = _
    rw [← hq5, hEq, hEq5, div_pow, mul_pow]
    field_simp [hq0.ne', h5pos.ne'] <;> linear_combination
      (RNotes.PartI.Chapter02.T1RRAnalytic.E q)^6 * hExp
  have hf := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real q hq0 hq1
  rw [← hA] at hf
  have hx := pow_pos (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q hq0 hq1) 5
  let t : ℝ := (ch02Aprime (n : ℝ)^6 + 11)/2
  have ht : 2*t = 1/(RNotes.PartI.Chapter02.R q)^5 -
      (RNotes.PartI.Chapter02.R q)^5 := by
    dsimp [t]
    linarith only [hf]
  have hrad := RNotes.PartI.Chapter03.RRRealQuinticConsequences.radical_inverse hx ht
  dsimp only
  change rrG (q : ℂ) ≠ 0 ∧
    ch02FReal (Real.exp (-10 * (Real.sqrt (n : ℝ)*Real.pi))) ≠ 0 ∧
    0 ≤ (n : ℝ) ∧ 0 ≤ t*t+1 ∧ ch02RReal q ^ 5 = Real.sqrt (t*t+1)-t
  refine ⟨?_, ?_, hnR.le, by nlinarith only [sq_nonneg t], ?_⟩
  · rw [hG]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hnorm
  · rw [← hq5', hEq5]
    exact h5pos.ne'
  · rw [hR, ← pow_two]
    exact hrad.symm
