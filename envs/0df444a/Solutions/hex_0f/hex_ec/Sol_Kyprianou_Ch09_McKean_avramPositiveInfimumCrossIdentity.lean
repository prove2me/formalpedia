-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.avramPositiveInfimumCrossIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:54:47.842066+00:00
-- url     : https://prove2.me/submissions/deac16d7-3790-4cc8-8772-b98b2fd7da6b

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_6a.hex_13.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_wh_gap_normalisation
import Theorems.hex_a4.hex_d6.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_supremum_lintegral_rate_gap
import Theorems.hex_63.hex_88.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_drawdown_infimum_all_borel_reward
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The positive-discount killed running infimum has the pole-free
Wiener–Hopf transform identity below the positive root, on the actual
Avram source path and a standard exponential clock. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (q φ b : ℝ)
    (hq : 0 < q) (hφ : 0 < φ) (hRoot : X.ψ φ = q)
    (hb : 0 ≤ b) (hbφ : b < φ) (hGap : X.ψ b < q)
    (hI : AEMeasurable (fun p : Ω × ℝ => sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X t p.1}) (P.prod (expMeasure q)))
    (hI0 : ∀ᵐ p : Ω × ℝ ∂(P.prod (expMeasure q)),
      sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ p.2.toNNReal ∧ y = X.X t p.1} ≤ 0) :
    φ * (q-X.ψ b) * (∫ p : Ω × ℝ, Real.exp
        (b * sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ p.2.toNNReal ∧ y = X.X t p.1})
      ∂(P.prod (expMeasure q))) = q*(φ-b) := by
  let M := P.prod (expMeasure q)
  let S := fun p : Ω × ℝ => runningSup X p.2.toNNReal p.1
  let D := fun p : Ω × ℝ => S p - X.X p.2.toNNReal p.1
  let I := fun p : Ω × ℝ => sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ p.2.toNNReal ∧ y = X.X t p.1}
  let a := ∫⁻ p, ENNReal.ofReal (Real.exp (b * S p)) ∂M
  let c := ∫⁻ p, ENNReal.ofReal (Real.exp (-b * D p)) ∂M
  let L := fun p => Real.exp (b * I p)
  have hW : ENNReal.ofReal (q-X.ψ b) * (a*c) = ENNReal.ofReal q :=
    avram_ws01e_bt_new_original_clock_wh_gap_normalisation X q hq b hb hGap
  have hS : ENNReal.ofReal (φ-b) * a = ENNReal.ofReal φ :=
    avram_ws01e_bt_new_original_clock_supremum_lintegral_rate_gap X q hq φ hφ hRoot b hbφ
  have hBoth : ENNReal.ofReal φ * ENNReal.ofReal (q-X.ψ b) * c =
      ENNReal.ofReal q * ENNReal.ofReal (φ-b) := by
    rw [← hS, ← hW]
    ac_rfl
  have hF : Measurable (fun d : ℝ => ENNReal.ofReal (Real.exp (-b*d))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hD : c = ∫⁻ p, ENNReal.ofReal (L p) ∂M := by
    have h := avram_ws01e_bt_new_original_clock_drawdown_infimum_all_borel_reward X q hq _ hF
    simpa only [c,D,S,M,L,I,X.X_zero,zero_add,mul_neg,neg_mul,neg_neg] using h
  haveI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  have hInt : Integrable L M := by
    apply (integrable_const (1 : ℝ)).mono' ((Real.measurable_exp.aemeasurable.comp_aemeasurable
      (aemeasurable_const.mul hI))).aestronglyMeasurable
    filter_upwards [hI0] with p hp
    change ‖Real.exp (b * I p)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb hp)
  have hc : c.toReal = ∫ p, L p ∂M := by
    rw [hD, ← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.exp_nonneg _)]
  have hR := congrArg ENNReal.toReal hBoth
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hGap.le), ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hbφ.le),hc] using hR
