-- Prove2me | solution 1 for Noba2021.Bridges.drawdownDiscountContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:44:46.188573+00:00
-- url     : https://prove2.me/submissions/4768ce52-c77a-4215-ba52-c3884e6596a3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d3.hex_83.Thm_Noba2021_Bridges_adaptedDrawdownRegularVersion
import Theorems.hex_03.hex_04.Thm_Noba2021_Bridges_drawdownPassageContinuous
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) (hB : ¬ BV M) : Continuous (nu M q) := by
  obtain ⟨D,hDa,hDc,_,hDe⟩ := Noba2021.Bridges.adaptedDrawdownRegularVersion M
  let G (a : ℝ) (ω : Ω) := disc q (firstAbove D a ω)
  have he (a : ℝ) : nu M q a = ∫ ω, G a ω ∂P := by
    apply integral_congr_ae
    filter_upwards [hDe] with ω ho
    change disc q (firstBelow (upper M a a) 0 ω) = disc q (firstAbove D a ω)
    congr 1
    unfold firstBelow firstAbove
    congr 1
    ext t
    simp only [mem_setOf_eq,upper,sub_self,← ho,sub_neg]
  have hC := Noba2021.Bridges.discountContinuous q hq
  have hm (a : ℝ) : Measurable (G a) := hC.measurable.comp
    (Noba2021.Bridges.strictPositivePassageMeasurable D a
      (fun t => (hDa t).mono (F.le t) le_rfl) hDc)
  have hDq := Noba2021.Bridges.discountedTwoExitOrder q hq.le
  have hb (a : ℝ) (ω : Ω) : ‖G a ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hDq.2.1 _).1]
    exact (hDq.2.1 _).2
  rw [show nu M q = (fun a => ∫ ω, G a ω ∂P) from funext he]
  apply continuous_iff_continuousAt.mpr
  intro a
  change Tendsto (fun b => ∫ ω, G b ω ∂P) (𝓝 a) (𝓝 (∫ ω, G a ω ∂P))
  have hP := Noba2021.Bridges.drawdownPassageContinuous M hB D hDa
    (Eventually.of_forall hDc) hDe a
  exact tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝 a) (F:=G)
    (f:=G a) (fun _ => 1)
    (Eventually.of_forall (fun i => (hm i).aestronglyMeasurable))
    (Eventually.of_forall (fun i => Eventually.of_forall (hb i))) (integrable_const _)
    (hP.mono fun ω ho => (hC.continuousAt.comp ho).tendsto)
