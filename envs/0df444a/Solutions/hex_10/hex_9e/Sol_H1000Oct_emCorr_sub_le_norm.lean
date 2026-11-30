-- Prove2me | solution 1 for H1000Oct.emCorr_sub_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:57:23.334206+00:00
-- url     : https://prove2.me/submissions/e6fbd931-cf3e-4b96-8191-d13167c37238

import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_45.hex_81.Def_ArdaRH65K_Turing121_ArctanTaylor
import Definitions.hex_43.hex_d5.Def_ArdaRH65K_Turing121_ArgHoriz
import Definitions.hex_6b.hex_7b.Def_ArdaRH65K_Turing121_DiffractionCore
import Definitions.hex_13.hex_8e.Def_ArdaRH65K_Turing121_DlvpTheta
import Definitions.hex_0b.hex_d7.Def_ArdaRH65K_Turing121_DlvpZetaRateEffective
import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_a7.hex_2c.Def_ArdaRH65K_Turing121_EMZetaHighCheck
import Definitions.hex_30.hex_c6.Def_ArdaRH65K_Turing121_EMZetaOfflineCheck
import Definitions.hex_48.hex_41.Def_ArdaRH65K_Turing121_EMZetaOfflineCore
import Definitions.hex_3e.hex_28.Def_ArdaRH65K_Turing121_EMZetaOfflineEval
import Definitions.hex_d7.hex_f2.Def_ArdaRH65K_Turing121_EMZetaOfflineSlab
import Definitions.hex_20.hex_cf.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabCheck
import Definitions.hex_dc.hex_2b.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabClear
import Definitions.hex_7a.hex_58.Def_ArdaRH65K_Turing121_EMZetaOfflineSound
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Definitions.hex_61.hex_33.Def_ArdaRH65K_Turing121_EdgeClearGlue
import Definitions.hex_dd.hex_36.Def_ArdaRH65K_Turing121_H1000Octant
import Definitions.hex_bf.hex_16.Def_ArdaRH65K_Turing121_Probes_ArbEconomics_Zeta
import Definitions.hex_e7.hex_43.Def_ArdaRH65K_Turing121_RHInBoxAnalytic
import Definitions.hex_b4.hex_31.Def_ArdaRH65K_Turing121_StripRepr
import Definitions.hex_17.hex_2a.Def_ArdaRH65K_Turing121_StripReprR1
import Definitions.hex_04.hex_96.Def_ArdaRH65K_Turing121_TuringBand
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Mathlib
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.IntervalCases
import Theorems.hex_18.hex_04.Thm_ArbEcon_Off_norm_poch_sub_le
namespace ArbEcon
end ArbEcon
namespace ArbEcon.Off
end ArbEcon.Off
namespace ZetaReflection
end ZetaReflection
namespace ZetaReflection.EMHigh
end ZetaReflection.EMHigh

/-  H1000Octant.lean -- lane h1000-integrate: the kernel-checked OCTANT PIECE, the evaluator side of
    brick K6c (`ArgHoriz`) for the horizontal edges `[2, -1] + i T` of the RvM rectangles.

    `ArgHoriz.hAH_of_octCert_boxes` reduces `argChangeHoriz ζ T 2 (-1) ∈ [L, H]` to an octant
    certificate: breakpoints `2 = p 0 > p 1 > … > p m = -1`, one octant label `k j` per piece, and
    the no-crossing facts `0 < octX (k j) ζ(x + i T)` for every `x` of piece `j`, plus two point
    enclosures at `x = 2` and `x = -1`.  This file proves the no-crossing fact of ONE piece from ONE
    run of the off-line evaluator (`EMZetaOfflineEval`, `p + 1` accumulators) at the piece center
    `c = σc + i tc` and ONE Boolean check run by `decide +kernel`:

      A1. `emCorr_sub_le_norm`, `norm_emCorr_le_norm` -- the correction-factor bounds of
          `EMZetaOfflineSlab` with `a ≤ ‖c - 1‖` in place of `a ≤ Im c` (so they hold near `s = 1`
          at small heights);
      A2. `emFinite_taylor_le_G` -- the Taylor model of the EM finite part for ANY real part of the
          center: `‖n^(-c)‖ ≤ G` for `n ≤ N` (`G = 1` for `σc ≥ 0`, `N^(-σc)` for `σc < 0`);
      B.  `pochNormSq_mono_abs`, `em_remainder_horiz` -- the order-(2K+1) remainder uniformly on a
          horizontal segment `xlo ≤ x ≤ xhi` (negative `x` allowed, `x > -2K`);
          `natCpow_norm_le_of_pow` -- the `G` certificate `Gd^q N^b ≤ Gn^q N^a`;
      C.  `octLo`, `octUp`, `sumOct`, `checkOct`, `checkOct_sound` -- the kernel check
          `Σ_{k=1}^p |octX (W_k)| r^k/k! + (|α| + |β|) F < octX (W_0)` on the evaluator balls;
      D.  `piece_octX_pos` -- THE PIECE: for every real `x` with `|x - σc| ≤ r`,
          `0 < ArgHoriz.octX kk (ζ(x + i tc))`.  Along a horizontal piece `h = x - σc` is REAL, so
          the octant projection of the Taylor polynomial is a real polynomial in `h` and only the
          projections `octX (W_k)` enter;
      E.  `abs_sub_le_of_mem_uIcc`, `budget_mono` -- small helpers for the generated certificates.

    Trust: every theorem is proved from its stated hypotheses; axioms [propext, Classical.choice,
    Quot.sound] (AxiomGuardAllZerosKernel_h1000).  No `sorry`.
    conjecture1_proved = False.  Finite interval arithmetic along finitely many segments; nothing
    here bears on the Riemann Hypothesis.
-/



open Complex ZetaReflection ZetaReflection.EMHigh
open scoped Nat Real

section
namespace H1000Oct
end H1000Oct
open H1000Oct

open ArbEcon ArbEcon.Off

/-! ## A1. The correction factor, with `a ≤ ‖c - 1‖`. -/

theorem solution (K N : ℕ) (hN : 1 ≤ N) (c h : ℂ) (r a U : ℝ) (hr : ‖h‖ ≤ r) (ha : 0 < a)
    (hnc : a ≤ ‖c - 1‖) (hns : a ≤ ‖c + h - 1‖) (hU0 : 0 ≤ U) (hU : ∀ j, j < 2 * K → ‖c + j‖ ≤ U) :
    ‖emCorr K (c + h) N - emCorr K c N‖ ≤ corrVar K N r a U := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc1 : c - 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnc; linarith
  have hs1 : c + h - 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hns; linarith
  unfold emCorr corrVar
  have e : ((N : ℂ) / (c + h - 1) + 1 / 2
        + ∑ i ∈ Finset.range (2 * K - 1),
            (bernoulli (i + 2) : ℂ) * poch (c + h) (i + 1) / ((i + 2)! : ℂ) / (N : ℂ) ^ (i + 1))
      - ((N : ℂ) / (c - 1) + 1 / 2
        + ∑ i ∈ Finset.range (2 * K - 1),
            (bernoulli (i + 2) : ℂ) * poch c (i + 1) / ((i + 2)! : ℂ) / (N : ℂ) ^ (i + 1))
      = (N : ℂ) * (-h) / ((c + h - 1) * (c - 1))
        + ∑ i ∈ Finset.range (2 * K - 1),
            (bernoulli (i + 2) : ℂ) / ((i + 2)! : ℂ) * (poch (c + h) (i + 1) - poch c (i + 1))
              / (N : ℂ) ^ (i + 1) := by
    have hfr : (N : ℂ) / (c + h - 1) - (N : ℂ) / (c - 1) = (N : ℂ) * (-h) / ((c + h - 1) * (c - 1)) := by
      field_simp; ring
    have hsum : ∑ i ∈ Finset.range (2 * K - 1),
          ((bernoulli (i + 2) : ℂ) * poch (c + h) (i + 1) / ((i + 2)! : ℂ) / (N : ℂ) ^ (i + 1)
            - (bernoulli (i + 2) : ℂ) * poch c (i + 1) / ((i + 2)! : ℂ) / (N : ℂ) ^ (i + 1))
        = ∑ i ∈ Finset.range (2 * K - 1),
            (bernoulli (i + 2) : ℂ) / ((i + 2)! : ℂ) * (poch (c + h) (i + 1) - poch c (i + 1))
              / (N : ℂ) ^ (i + 1) := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [← hsum, Finset.sum_sub_distrib, ← hfr]; ring
  rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : a * a ≤ ‖c + h - 1‖ * ‖c - 1‖ := mul_le_mul hns hnc ha.le (norm_nonneg _)
    calc (N : ℝ) * ‖h‖ * a ^ 2 ≤ (N : ℝ) * r * a ^ 2 := by gcongr
      _ = (N : ℝ) * r * (a * a) := by ring
      _ ≤ (N : ℝ) * r * (‖c + h - 1‖ * ‖c - 1‖) := by
          have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hr
          gcongr
  · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
    intro i hi
    have hi' : i + 1 ≤ 2 * K := by
      have := Finset.mem_range.mp hi; omega
    have hp := norm_poch_sub_le c h r U hr hU0 (i + 1) (fun j hj => hU j (by omega))
    have hb : ‖((bernoulli (i + 2) : ℚ) : ℂ)‖ = |((bernoulli (i + 2) : ℚ) : ℝ)| := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast, hb]
    have hF : (0 : ℝ) < ((i + 2)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hNp : (0 : ℝ) < (N : ℝ) ^ (i + 1) := by positivity
    gcongr
