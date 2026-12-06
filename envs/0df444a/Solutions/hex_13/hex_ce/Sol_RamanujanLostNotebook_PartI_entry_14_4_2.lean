-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:53:52.061362+00:00
-- url     : https://prove2.me/submissions/548f5dd8-03be-407f-beca-ad7901bcd163

import Definitions.hex_fc.hex_b8.Def_RamanujanLostNotebook_PartI_ch14_ch14CFDen
import Definitions.hex_45.hex_38.Def_RamanujanLostNotebook_PartI_ch14_ch14R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_f8.hex_d0.Def_RNotes_PartI_Chapter14_Entry_14_4_2
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_4_2`

Title: Lower-endpoint integral for the Rogers–Ramanujan fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.4.2, p. 325.
Follows from: `RNotes.PartI.Chapter14.Entry_14_4_2.entry_14_4_2 (q : ℝ) : RNotes.PartI.Chapter14.entry_14_4_2 q`, statement def `RNotes.PartI.Chapter14.entry_14_4_2` (hypothesis `0 ≤ q ∧ q < 1`, integrand with the corrected `f(-t^(1/5))`, as in the node).
Difference: rnote `R q` is the product form `q^(1/5) * Re((q; q^5)_∞ (q^4; q^5)_∞ / ((q^2; q^5)_∞ (q^3; q^5)_∞))`; platform `ch14R q` is the series form `q^(1/5) * Re (rrH q) / Re (rrG q)`. They agree by the Rogers-Ramanujan identities; `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC` states `H q / G q` as this product quotient (its fit is unchecked).
Difference: the node adds conjuncts absent from rnote: `(rrG q).re ≠ 0`, the convergence of the finite continued fractions `q^(1/5) / ch14CFDen q N 1` to `ch14R q`, nonvanishing of the integrand's denominator, and `IntegrableOn` of the integrand. Whether rnote has a usable continued-fraction convergence theorem is unchecked (`RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC` is a candidate).
Difference: the rnote equation lives in `ℂ` (`Complex.exp` of a complex interval integral over `0..q`); the node is real, with `Real.exp` and a set integral over `Set.Ioo 0 q` of real parts. Bridging needs `intervalIntegral.integral_of_le`, `Ioc` versus `Ioo` (a.e. equal), and that the integrand is real for real `t`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
-- The two series use the same finite Euler products as Chapter 3.
private theorem entry1442_finite_bridge (z : ℂ) (n : ℕ) :
    qPoch z z n = RNotes.Upstream.finiteQPochhammer z n := by
  calc
    qPoch z z n = RNotes.Upstream.finiteQPoch z z n :=
      (RNotes.finiteQPoch_eq_prod_range z z n).symm
    _ = RNotes.Upstream.finiteQPochhammer z n :=
      RNotesQseries.qPoch_q_eq_qPochhammer z n

private theorem entry1442_G_bridge (z : ℂ) :
    rrG z = RNotes.PartI.Chapter03.G z := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry1442_finite_bridge, pow_two]

private theorem entry1442_H_bridge (z : ℂ) :
    rrH z = RNotes.PartI.Chapter03.H z := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry1442_finite_bridge, show n ^ 2 + n = n * (n + 1) by ring]

-- Both series are embedded real numbers, and G is strictly positive,
-- by the proved Rogers--Ramanujan identities.
private theorem entry1442_series_real (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    ∃ g h : ℝ, 0 < g ∧ rrG (q : ℂ) = (g : ℂ) ∧
      rrH (q : ℂ) = (h : ℂ) := by
  have habs : |q| < 1 := by rwa [abs_of_nonneg h0]
  have hqc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using habs
  have hp (k : ℕ) (hk : k ≠ 0) : |q ^ k| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) habs hk
  let P : ℕ → ℝ := fun k => RNotes.PartI.Chapter02.qPochR (q ^ k) (q ^ 5)
  have hP (k : ℕ) (hk : k ≠ 0) : 0 < P k :=
    RNotes.PartI.Chapter02.qPochR_pos _ _ (hp k hk) (hp 5 (by decide))
  have hc (k : ℕ) : (P k : ℂ) =
      RNotes.PartI.Chapter03.poch ((q : ℂ) ^ k) ((q : ℂ) ^ 5) := by
    simpa only [P, Complex.ofReal_pow] using
      RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast
        (q ^ k) (q ^ 5) (hp 5 (by decide))
  have hc1 : (P 1 : ℂ) = RNotes.PartI.Chapter03.poch (q : ℂ) ((q : ℂ) ^ 5) := by
    simpa only [pow_one] using hc 1
  refine ⟨1 / (P 1 * P 4), 1 / (P 2 * P 3), ?_, ?_, ?_⟩
  · exact div_pos zero_lt_one (mul_pos (hP 1 (by decide)) (hP 4 (by decide)))
  · rw [entry1442_G_bridge,
      RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G _ hqc,
      ← hc1, ← hc 4]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
  · rw [entry1442_H_bridge,
      RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H _ hqc,
      ← hc 2, ← hc 3]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]

-- Chapter 2 indexes a tail by the predecessor of its first exponent.
private theorem entry1442_tail_bridge (q : ℝ) (N k : ℕ) :
    ch14CFDen q N (k + 1) = RNotes.PartI.Chapter02.cfTail q N k := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih =>
    rw [ch14CFDen, RNotes.PartI.Chapter02.cfTail, ih (k + 1)]

private theorem entry1442_approx_bridge (q : ℝ) (N : ℕ) :
    Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1 =
      RNotes.PartI.Chapter02.rrApprox q N := by
  unfold RNotes.PartI.Chapter02.rrApprox
  rw [show ch14CFDen q N 1 = RNotes.PartI.Chapter02.cfTail q N 0 from
    entry1442_tail_bridge q N 0]
  rw [Real.rpow_eq_pow]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    (rrG (q : ℂ)).re ≠ 0 ∧
    Filter.Tendsto
      (fun N : ℕ =>
        Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1)
      Filter.atTop (nhds (ch14R q)) ∧
    (∀ t : ℝ, t ∈ Set.Ioo 0 q →
      (eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re ≠ 0) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
            Real.rpow t (4 / 5 : ℝ)))
      (Set.Ioo 0 q) ∧
    ch14R q = (Real.sqrt 5 - 1) / 2 - Real.sqrt 5 /
      (1 + (3 + Real.sqrt 5) / 2 *
        Real.exp ((1 / Real.sqrt 5) *
          ∫ t in Set.Ioo 0 q,
            (eulerF (t : ℂ)).re ^ 5 /
              ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
                Real.rpow t (4 / 5 : ℝ)))) := by
  have habs : |q| < 1 := by rwa [abs_of_nonneg h0]
  have hqc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using habs
  obtain ⟨g, h, hgpos, hg, hh⟩ := entry1442_series_real q h0 h1
  have hG : RNotes.PartI.Chapter03.G (q : ℂ) = (g : ℂ) :=
    (entry1442_G_bridge _).symm.trans hg
  have hH : RNotes.PartI.Chapter03.H (q : ℂ) = (h : ℂ) :=
    (entry1442_H_bridge _).symm.trans hh
  have hg0 : (rrG (q : ℂ)).re ≠ 0 := by
    simpa only [hg, Complex.ofReal_re] using hgpos.ne'
  have hquot : ch14R q = Real.rpow q (1 / 5 : ℝ) *
      (RNotes.PartI.Chapter03.H (q : ℂ) / RNotes.PartI.Chapter03.G (q : ℂ)).re := by
    unfold ch14R
    rw [hg, hh, hH, hG, ← Complex.ofReal_div]
    simp only [Complex.ofReal_re]
    ring
  have hR : ch14R q = RNotes.PartI.Chapter14.R q := by
    rw [hquot, RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC _ hqc]
    rfl
  have hconv : Filter.Tendsto
      (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1)
      Filter.atTop (nhds (ch14R q)) := by
    by_cases hz : q = 0
    · have hr : Real.rpow q (1 / 5 : ℝ) = 0 := by
        rw [hz]
        exact Real.zero_rpow (by norm_num)
      simp only [ch14R, hr, zero_mul, zero_div]
      exact tendsto_const_nhds
    · have hpos : 0 < q := lt_of_le_of_ne h0 (Ne.symm hz)
      have ht := RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_tendsto_real_H_div_G
        q hpos h1
      simp only [Real.rpow_eq_pow] at hquot
      rw [← hquot] at ht
      have he : (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1) =
          RNotes.PartI.Chapter02.rrApprox q :=
        funext (entry1442_approx_bridge q)
      rw [he]
      exact ht
  have hE (z : ℂ) : eulerF z = RNotes.eulerFunction z := rfl
  obtain ⟨hd, hi, hf⟩ :=
    RNotes.PartI.Chapter14.Entry_14_4_2.entry_14_4_2_real_conditions q h0 h1
  refine ⟨hg0, hconv, ?_, ?_, ?_⟩
  · simpa only [hE] using hd
  · simpa only [hE] using hi
  · rw [hR]
    simpa only [hE] using hf
