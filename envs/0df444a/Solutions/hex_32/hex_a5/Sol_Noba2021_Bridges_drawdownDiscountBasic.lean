-- Prove2me | solution 1 for Noba2021.Bridges.drawdownDiscountBasic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:04:37.873975+00:00
-- url     : https://prove2.me/submissions/dfef7701-77ce-4459-8381-12625f1cf8c3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) :
    Antitone (nu M q) ∧ Tendsto (nu M q) atTop (𝓝 0) := by
  obtain ⟨D,hDm,hDc,hDb,hDa⟩ := Noba2021.Bridges.drawdownRegularVersion M
  let G (a : ℝ) (ω : Ω) := disc q (firstAbove D a ω)
  have he (a : ℝ) : nu M q a = ∫ ω, G a ω ∂P := by
    apply integral_congr_ae
    filter_upwards [hDa] with ω ho
    change disc q (firstBelow (upper M a a) 0 ω) = disc q (firstAbove D a ω)
    congr 1
    unfold firstBelow firstAbove
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq,upper,sub_self,← ho,sub_neg]
  have hDₘ : @Measurable ℝ≥0∞ ℝ _ _ (fun t => disc q t) := by
    have H (t : ℝ≥0∞) : disc q t = if t=⊤ then 0 else Real.exp (-q*t.toReal) := rfl
    simp_rw [H]
    exact Measurable.ite (measurableSet_singleton _) measurable_const
      (Real.continuous_exp.measurable.comp (measurable_const.mul ENNReal.measurable_toReal))
  have hm (a : ℝ) : Measurable (G a) := hDₘ.comp
    (Noba2021.Bridges.strictPositivePassageMeasurable D a hDm hDc)
  have hDq := Noba2021.Bridges.discountedTwoExitOrder q hq.le
  have hb (a : ℝ) (ω : Ω) : ‖G a ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hDq.2.1 _).1]
    exact (hDq.2.1 _).2
  have hi (a : ℝ) : Integrable (G a) P :=
    (integrable_const (1:ℝ)).mono' (hm a).aestronglyMeasurable (Eventually.of_forall (hb a))
  constructor
  · intro a b hab
    rw [he,he]
    refine integral_mono (hi b) (hi a) (fun ω => hDq.1 ?_)
    exact (Noba2021.Bridges.strictPassageOrder D D ω a b hab (fun _ => le_rfl)).1
  · rw [show nu M q = (fun a => ∫ ω, G a ω ∂P) from funext he]
    have hlim (ω : Ω) : Tendsto (fun a => G a ω) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun a => hb.trans_le (hDq.2.1 _).1),?_⟩
      intro b hb'
      have hdec : Tendsto (fun t : ℝ => Real.exp (-q*t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,neg_mul,id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_const_mul_atTop_of_pos hq).2 (tendsto_id (x := atTop)))
      obtain ⟨T,hT,hB⟩ := ((eventually_gt_atTop (0:ℝ)).and (hdec.eventually (gt_mem_nhds hb'))).exists
      obtain ⟨C,hC⟩ := hDb ω T.toNNReal
      filter_upwards [eventually_ge_atTop C] with a ha
      have hh : ((T.toNNReal:ℝ≥0):WithTop ℝ≥0) ≤ firstAbove D a ω := by
        apply le_sInf
        rintro t ⟨r,hr,hDr,rfl⟩
        have hrr : T.toNNReal ≤ r := by
          by_contra! hnr
          exact (hC r hnr.le).not_gt (ha.trans_lt hDr)
        exact_mod_cast hrr
      refine (hDq.1 hh).trans_lt ?_
      simpa only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe,Real.coe_toNNReal _ hT.le,neg_mul] using hB
    have H := tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=atTop) (F:=G)
      (f:=fun _ => (0:ℝ)) (fun _ => 1)
      (Eventually.of_forall (fun i => (hm i).aestronglyMeasurable))
      (Eventually.of_forall (fun i => Eventually.of_forall (hb i))) (integrable_const _)
      (Eventually.of_forall hlim)
    simpa only [integral_zero] using H
