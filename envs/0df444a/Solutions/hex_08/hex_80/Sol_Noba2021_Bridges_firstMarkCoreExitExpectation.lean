-- Prove2me | solution 1 for Noba2021.Bridges.firstMarkCoreExitExpectation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:56.458908+00:00
-- url     : https://prove2.me/submissions/8c9a070e-0340-42ef-8d3b-5fab62cb5aec

import Theorems.hex_dc.hex_a6.Thm_Noba2021_Bridges_exponentialClockDiscountSurvival
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q r : ℝ) (hq : 0<q) (hr : 0<r) (A B : Ω → WithTop ℝ≥0)
    (hA : Measurable A) (hB : Measurable B) :
    (∫ p : Ω × ℝ, if A p.1<B p.1 ∧ A p.1≠⊤ ∧ (↑((A p.1).untopD 0):ℝ)<p.2
      then disc q (A p.1) else 0 ∂(P.prod (expMeasure r))) =
      ∫ ω, if A ω<B ω then disc (q+r) (A ω) else 0 ∂P := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let f (p : Ω × ℝ) : ℝ := if A p.1<B p.1 ∧ A p.1≠⊤ ∧ (↑((A p.1).untopD 0):ℝ)<p.2
      then disc q (A p.1) else 0
  have hd : Measurable (disc q) := (Noba2021.Bridges.discountContinuous q hq).measurable
  have ht : Measurable (fun ω => (↑((A ω).untopD 0):ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((WithTop.measurable_untopD (0:ℝ≥0)).comp hA)
  have hm : Measurable f :=
    Measurable.ite ((measurableSet_lt (hA.comp measurable_fst) (hB.comp measurable_fst)).inter
      ((hA (measurableSet_singleton (⊤ : WithTop ℝ≥0))).compl.preimage measurable_fst |>.inter
        (measurableSet_lt (ht.comp measurable_fst) measurable_snd)))
      (hd.comp (hA.comp measurable_fst)) measurable_const
  have hb (p : Ω × ℝ) : ‖f p‖≤1 := by
    unfold f
    split_ifs with h
    · have hNon : 0≤(↑((A p.1).untopD 0):ℝ) := NNReal.coe_nonneg _
      rw [disc,if_neg h.2.1,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hNon)
    · simp
  change (∫ p,f p ∂P.prod (expMeasure r))=_
  rw [integral_prod f (Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb))]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  by_cases h : A ω<B ω
  · simp only [f,h,true_and,if_true]
    exact Noba2021.Bridges.exponentialClockDiscountSurvival q r hr (A ω)
  · simp [f,h]
