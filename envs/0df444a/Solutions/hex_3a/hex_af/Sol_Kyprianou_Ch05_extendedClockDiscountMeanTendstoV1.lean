-- Prove2me | solution 1 for Kyprianou.Ch05.extendedClockDiscountMeanTendstoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:37:27.531419+00:00
-- url     : https://prove2.me/submissions/e7af81a4-61cb-452c-bd3c-67064015b581

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Extended exponential discount is bounded and continuous, including
at infinity, so increasing stopping clocks give convergence of means. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (Tn : ℕ → Ω → WithTop ℝ≥0) (T : Ω → WithTop ℝ≥0)
    (hTn : ∀ n, IsStoppingTime F (Tn n)) (hT : IsStoppingTime F T)
    (hm : ∀ w, Monotone (fun n => Tn n w)) (hTsup : ∀ w, T w = ⨆ n, Tn n w) :
    let D := fun t : WithTop ℝ≥0 => if t = ⊤ then 0 else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : ℝ≥0) : ℝ)))
    Tendsto (fun n => ∫⁻ w, D (Tn n w) ∂P) atTop
      (nhds (∫⁻ w, D (T w) ∂P)) := by
  dsimp only
  let D := fun t : WithTop ℝ≥0 => if t = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (-((t.untopD 0 : ℝ≥0) : ℝ)))
  change Tendsto (fun n => ∫⁻ w, D (Tn n w) ∂P) atTop
      (nhds (∫⁻ w, D (T w) ∂P))
  let iso : WithTop ℝ≥0 ≃o ℝ≥0∞ :=
    { toFun := fun t => t, invFun := fun t => t,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_rel_iff' := Iff.rfl }
  have he (t : WithTop ℝ≥0) : D t = EReal.exp (-(iso t : EReal)) := by
    induction t using WithTop.recTopCoe with
    | top => simp [D, iso]
    | coe r =>
      simp only [D, WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
      change _ = EReal.exp (-((r : ℝ≥0∞) : EReal))
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, EReal.exp_coe]
  have hDc : Continuous D := by
    rw [funext he]
    exact ENNReal.continuous_exp.comp (continuous_neg.comp
      (continuous_coe_ennreal_ereal.comp iso.continuous))
  have hDm : Measurable D := by
    apply Measurable.ite (measurableSet_singleton ⊤) measurable_const
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0))))
  have hDb (t : WithTop ℝ≥0) : D t ≤ 1 := by
    induction t using WithTop.recTopCoe with
    | top => simp [D]
    | coe r =>
      simp only [D, WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.2))
  apply tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun n => (hDm.comp ((hTn n).measurable.mono
      (hTn n).measurableSpace_le le_rfl)).aemeasurable)
  · exact fun n => Eventually.of_forall fun w => hDb _
  · simp
  · apply Eventually.of_forall
    intro w
    rw [hTsup w]
    exact (hDc.continuousAt.tendsto.comp (tendsto_atTop_iSup (hm w)))
