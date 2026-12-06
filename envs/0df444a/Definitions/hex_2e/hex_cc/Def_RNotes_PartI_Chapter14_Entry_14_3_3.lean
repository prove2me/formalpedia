-- Prove2me | Definitions.hex_2e.hex_cc.Def_RNotes_PartI_Chapter14_Entry_14_3_3
-- name    : RNotes_PartI_Chapter14_Entry_14_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:04:18.566687+00:00
-- url     : https://prove2.me/theorems/2ecc4aff-644a-5493-8bf4-a3c7ec6ac729
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_3_3
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_3_3 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_77.hex_23.Def_RNotes_PartI_Chapter18_Entry_18_2_5
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 14.3.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.3.3.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_3_3` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_3_3

open RNotes RNotes.PartI.Chapter14

open Set MeasureTheory intervalIntegral
open RNotes.PartI.Chapter02.ProductDerivative
open scoped BigOperators Topology

private theorem sq_disk1433 {z : ℂ} (hz : ‖z‖ < 1) : ‖z ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (by decide)

private noncomputable def psiProd1433 (z : ℂ) : ℂ :=
  movingProduct 2 2 z / movingProduct 1 2 z

/-- Gauss's product, with its denominator written as the odd progression. -/
private theorem psi_eq_psiProd1433 (z : ℂ) (hz : ‖z‖ < 1) :
    psi z = psiProd1433 z := by
  have hg : psi z =
      qPochhammerInfinity (z ^ 2) (z ^ 2) * qPochhammerInfinity (-z) z :=
    RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct z hz
  have ho :=
    RNotes.PartII.Chapter01.Entry_1_7_14.oddProduct_mul_negProduct z hz
  unfold psiProd1433
  apply (eq_div_iff (movingProduct_ne_zero 1 2 (by decide) (by decide) hz)).2
  rw [hg]
  simp only [movingProduct, pow_one]
  calc
    (qPochhammerInfinity (z ^ 2) (z ^ 2) * qPochhammerInfinity (-z) z) *
        qPochhammerInfinity z (z ^ 2) =
      qPochhammerInfinity (z ^ 2) (z ^ 2) *
        (qPochhammerInfinity z (z ^ 2) * qPochhammerInfinity (-z) z) := by ring
    _ = _ := by rw [ho, mul_one]

private theorem psi_zero1433 : psi 0 = 1 := by
  rw [psi_eq_psiProd1433 0 (by simp), psiProd1433,
    movingProduct_zero 2 2 (by decide), movingProduct_zero 1 2 (by decide)] <;>
    norm_num

private theorem psi_ratio1433 (z : ℂ) (hz : ‖z‖ < 1) :
    psi (-z) / psi z = movingProduct 1 2 z / movingProduct 1 2 (-z) := by
  have hn : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
  have ha := movingProduct_ne_zero 1 2 (by decide) (by decide) hz
  have hb := movingProduct_ne_zero 1 2 (by decide) (by decide) hn
  have he := movingProduct_ne_zero 2 2 (by decide) (by decide) hz
  rw [psi_eq_psiProd1433 (-z) hn, psi_eq_psiProd1433 z hz]
  unfold psiProd1433
  rw [show movingProduct 2 2 (-z) = movingProduct 2 2 z by
    simp only [movingProduct, neg_sq]]
  field_simp [ha, hb, he] <;> ring

/-- The two odd-progression log derivatives combine to the Lambert series
already proved in Part I, Entry 18.2.5. -/
private theorem lambert1433 (z : ℂ) (hz : ‖z‖ < 1) :
    movingLambertSum 1 2 z + movingLambertSum 1 2 (-z) =
      2 * psi (z ^ 2) ^ 4 := by
  by_cases hz0 : z = 0
  · subst z
    norm_num [movingLambertSum_zero 1 2 (by decide) (by decide), psi_zero1433]
  · have hnz : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
    have hs₁ := movingLambertTerm_summable 1 2 (by decide) (by decide) hz
    have hs₂ := movingLambertTerm_summable 1 2 (by decide) (by decide) hnz
    have h18 := RNotes.PartI.Chapter18.Entry_18_2_5.entry_18_2_5 z hz
    change z * psi (z ^ 2) ^ 4 =
      ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ) * z ^ (2 * n + 1) /
        (1 - z ^ (4 * n + 2))) at h18
    apply mul_left_cancel₀ hz0
    calc
      z * (movingLambertSum 1 2 z + movingLambertSum 1 2 (-z)) =
          ∑' n : ℕ, (z * (movingLambertTerm 1 2 z n +
            movingLambertTerm 1 2 (-z) n)) := by
        unfold movingLambertSum
        rw [← hs₁.tsum_add hs₂, tsum_mul_left]
      _ = ∑' n : ℕ, (2 * (((2 * n + 1 : ℕ) : ℂ) *
          z ^ (2 * n + 1) / (1 - z ^ (4 * n + 2)))) := by
        apply tsum_congr
        intro n
        have hi : 1 + 2 * n = 2 * n + 1 := by omega
        have hj : 2 * n + 1 - 1 = 2 * n := by omega
        have hev : (-z) ^ (2 * n) = z ^ (2 * n) := by
          rw [pow_mul (-z) 2 n, neg_sq, ← pow_mul]
        have hod : (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
          rw [pow_succ (-z) (2 * n), pow_succ z (2 * n), hev]
          ring
        have hm : 1 - z ^ (2 * n + 1) ≠ 0 := by
          simpa only [movingFactor, hi] using
            movingFactor_ne_zero 1 2 (by decide) hz n
        have hp : 1 + z ^ (2 * n + 1) ≠ 0 := by
          simpa only [movingFactor, hi, hod, sub_neg_eq_add] using
            movingFactor_ne_zero 1 2 (by decide) hnz n
        have hpow : z ^ (4 * n + 2) = (z ^ (2 * n + 1)) ^ 2 := by
          rw [← pow_mul]
          congr 1
          omega
        have hfac : 1 - z ^ (4 * n + 2) =
            (1 - z ^ (2 * n + 1)) * (1 + z ^ (2 * n + 1)) := by
          rw [hpow]
          ring
        calc
          _ = (((2 * n + 1 : ℕ) : ℂ) * z ^ (2 * n + 1) /
                (1 - z ^ (2 * n + 1))) +
              (((2 * n + 1 : ℕ) : ℂ) * z ^ (2 * n + 1) /
                (1 + z ^ (2 * n + 1))) := by
            simp only [movingLambertTerm, hi, hj, hev, hod, sub_neg_eq_add]
            rw [pow_succ' z (2 * n)]
            ring
          _ = _ := by
            rw [hfac]
            field_simp [hm, hp] <;> ring
      _ = z * (2 * psi (z ^ 2) ^ 4) := by
        rw [tsum_mul_left, ← h18]
        ring

/-- For real parameters in the disk, the odd product is a strictly positive
real number, so the principal complex logarithm is differentiable there. -/
private theorem odd_slit1433 (t : ℝ) (ht : |t| < 1) :
    movingProduct 1 2 (t : ℂ) ∈ Complex.slitPlane := by
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg t) ht (by decide)
  have hc := RNotes.PartI.Chapter05.ThetaConstants.ofReal_realQPoch t (t ^ 2) ht2
  have hp := RNotes.PartI.Chapter05.ThetaConstants.realQPoch_pos t (t ^ 2) ht ht2
  apply Or.inl
  change 0 < (qPochhammerInfinity ((t : ℂ) ^ 1) ((t : ℂ) ^ 2)).re
  rw [pow_one, ← Complex.ofReal_pow, ← hc, Complex.ofReal_re]
  exact hp

private theorem log_product_deriv1433 (z : ℂ) (hz : ‖z‖ < 1)
    (hs : movingProduct 1 2 z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ => Complex.log (movingProduct 1 2 w))
      (-movingLambertSum 1 2 z) z := by
  have h := (hasDerivAt_movingProduct 1 2 (by decide) (by decide) hz).clog hs
  have hn := movingProduct_ne_zero 1 2 (by decide) (by decide) hz
  convert h using 1 <;> field_simp [hn] <;> ring

private noncomputable def logRatio1433 (t : ℝ) : ℂ :=
  Complex.log (movingProduct 1 2 (t : ℂ)) -
    Complex.log (movingProduct 1 2 (-(t : ℂ)))

private theorem logRatio_zero1433 : logRatio1433 0 = 0 := by
  simp [logRatio1433]

private theorem logRatio_deriv1433 (t : ℝ) (ht : |t| < 1) :
    HasDerivAt logRatio1433 (-2 * psi ((t : ℂ) ^ 2) ^ 4) t := by
  have hc : ‖(t : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hn : ‖-(t : ℂ)‖ < 1 := by simpa only [norm_neg] using hc
  have hslit : movingProduct 1 2 (-(t : ℂ)) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_neg] using
      odd_slit1433 (-t) (by simpa only [abs_neg] using ht)
  have h₁ := log_product_deriv1433 (t : ℂ) hc (odd_slit1433 t ht)
  have h₂ := log_product_deriv1433 (-(t : ℂ)) hn hslit
  have h₂' : HasDerivAt (fun w : ℂ => Complex.log (movingProduct 1 2 (-w)))
      (movingLambertSum 1 2 (-(t : ℂ))) (t : ℂ) := by
    convert h₂.comp (t : ℂ) (hasDerivAt_id (t : ℂ)).neg using 1 <;> (try rfl) <;>
      simp [Function.comp_def]
  have hd : HasDerivAt logRatio1433
      (-movingLambertSum 1 2 (t : ℂ) - movingLambertSum 1 2 (-(t : ℂ))) t :=
    (h₁.sub h₂').comp_ofReal
  have he : -movingLambertSum 1 2 (t : ℂ) - movingLambertSum 1 2 (-(t : ℂ)) =
      -2 * psi ((t : ℂ) ^ 2) ^ 4 := by
    calc
      _ = -(movingLambertSum 1 2 (t : ℂ) +
            movingLambertSum 1 2 (-(t : ℂ))) := by ring
      _ = _ := by rw [lambert1433 (t : ℂ) hc]; ring
  rw [he] at hd
  exact hd

private theorem psiProd_cont1433 (z : ℂ) (hz : ‖z‖ < 1) :
    ContinuousAt psiProd1433 z := by
  unfold psiProd1433
  exact ((hasDerivAt_movingProduct 2 2 (by decide) (by decide) hz).continuousAt).div
    ((hasDerivAt_movingProduct 1 2 (by decide) (by decide) hz).continuousAt)
    (movingProduct_ne_zero 1 2 (by decide) (by decide) hz)

private theorem exp_logRatio1433 (t : ℝ) (ht : |t| < 1) :
    Complex.exp (logRatio1433 t) = psi (-(t : ℂ)) / psi (t : ℂ) := by
  have hc : ‖(t : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hn : ‖-(t : ℂ)‖ < 1 := by simpa only [norm_neg] using hc
  have ha := movingProduct_ne_zero 1 2 (by decide) (by decide) hc
  have hb := movingProduct_ne_zero 1 2 (by decide) (by decide) hn
  rw [logRatio1433, Complex.exp_sub, Complex.exp_log ha, Complex.exp_log hb]
  exact (psi_ratio1433 (t : ℂ) hc).symm

/-- Entry 14.3.3: `entry_14_3_3` holds for all parameters. -/
theorem entry_14_3_3  : RNotes.PartI.Chapter14.entry_14_3_3  := by
  unfold RNotes.PartI.Chapter14.entry_14_3_3
  intro q hq
  rcases hq with ⟨hq0, hq1⟩
  let g : ℝ → ℂ := fun t => psiProd1433 ((t : ℂ) ^ 2) ^ 4
  have ht_abs (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) q) : |t| < 1 := by
    rw [uIcc_of_le hq0.le] at ht
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt hq1
  have ht_disk (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) q) : ‖(t : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using ht_abs t ht
  have hg_eq (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) q) :
      g t = psi ((t : ℂ) ^ 2) ^ 4 := by
    dsimp only [g]
    rw [psi_eq_psiProd1433 _ (sq_disk1433 (ht_disk t ht))]
  have hg : ContinuousOn g (uIcc (0 : ℝ) q) := by
    intro t ht
    have hc : ContinuousAt (fun s : ℝ => (s : ℂ) ^ 2) t := by fun_prop
    have hd : ContinuousAt (fun s : ℝ => psiProd1433 ((s : ℂ) ^ 2)) t :=
      ContinuousAt.comp (f := fun s : ℝ => (s : ℂ) ^ 2) (x := t)
        (psiProd_cont1433 ((t : ℂ) ^ 2) (sq_disk1433 (ht_disk t ht))) hc
    change ContinuousWithinAt (fun s : ℝ => psiProd1433 ((s : ℂ) ^ 2) ^ 4) (uIcc 0 q) t
    exact (hd.pow 4).continuousWithinAt
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) q,
      HasDerivAt logRatio1433 (-2 * g t) t := by
    intro t ht
    rw [hg_eq t ht]
    exact logRatio_deriv1433 t (ht_abs t ht)
  have hint : IntervalIntegrable (fun t : ℝ => (-2 : ℂ) * g t) volume 0 q :=
    (continuousOn_const.mul hg).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul, logRatio_zero1433, sub_zero] at hFTC
  have hInt : (∫ t in (0 : ℝ)..q, g t) =
      ∫ t in (0 : ℝ)..q, psi (t ^ 2) ^ 4 := by
    apply intervalIntegral.integral_congr
    intro t ht
    simpa only [Complex.ofReal_pow] using hg_eq t ht
  rw [hInt] at hFTC
  have hqabs : |q| < 1 := by simpa only [abs_of_pos hq0] using hq1
  calc
    psi (-(q : ℂ)) / psi q = Complex.exp (logRatio1433 q) :=
      (exp_logRatio1433 q hqabs).symm
    _ = _ := by rw [← hFTC]

end RNotes.PartI.Chapter14.Entry_14_3_3


