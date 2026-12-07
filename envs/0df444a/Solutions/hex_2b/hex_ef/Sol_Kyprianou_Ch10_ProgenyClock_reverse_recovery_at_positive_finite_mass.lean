-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reverse_recovery_at_positive_finite_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:46:24.982127+00:00
-- url     : https://prove2.me/submissions/7399e67e-079e-4899-8f5c-79417f6379a5

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_00.hex_16.Thm_Kyprianou_Ch10_Bridges_reverse_lamperti_recovers_finite_population_at_occupation_time
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (r : Time)
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hR : ContinuousWithinAt (fun t => Y.process t w) (Ici r) r)
    (hPos : 0 < Y.process r w) (hMass : Y.process r w < ⊤)
    (hF : Clock.occupation Y.process w r < ⊤) :
    lampertiReverse Y w (Clock.occupation Y.process w r).toNNReal = some (Y.process r w).toReal := by
  obtain ⟨M,hM,hMt⟩ := exists_between hMass
  have he := (hR.eventually (lt_mem_nhds hPos)).and (hR.eventually (gt_mem_nhds hM))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  let δ : Time := ⟨ε / 2, by positivity⟩
  let b := r + δ
  have hδ : 0 < δ := by exact_mod_cast half_pos hε
  have hrb : r < b := lt_add_of_pos_right _ hδ
  have H (z : ℝ) (hz : z ∈ Ioc (r : ℝ) (b : ℝ)) :
      0 < Y.process z.toNNReal w ∧ Y.process z.toNNReal w < M := by
    have hz0 : 0 ≤ z := r.coe_nonneg.trans hz.1.le
    have hzr : r ≤ z.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hz0]
      exact hz.1.le
    apply hball
    refine ⟨?_,hzr⟩
    rw [Metric.mem_ball,NNReal.dist_eq,Real.coe_toNNReal _ hz0,
      abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
    have hb : (b : ℝ) = (r : ℝ) + ε / 2 := rfl
    linarith [hz.2]
  have hTail : (∫⁻ z in Ioc (r : ℝ) (b : ℝ), Y.process z.toNNReal w) < ⊤ := by
    have hBound : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioc (r : ℝ) (b : ℝ)),
        Y.process z.toNNReal w ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact (H z hz).2.le
    refine lt_of_le_of_lt (lintegral_mono_ae hBound) ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top hMt ENNReal.ofReal_lt_top
  have hFb : Clock.occupation Y.process w b ≠ ⊤ := by
    have hDisj : Disjoint (Icc (0 : ℝ) (r : ℝ)) (Ioc (r : ℝ) (b : ℝ)) :=
      disjoint_left.2 fun _ hs ht => ht.1.not_ge hs.2
    unfold Clock.occupation at hF ⊢
    rw [← Icc_union_Ioc_eq_Icc r.coe_nonneg (NNReal.coe_le_coe.mpr hrb.le),
      Measure.restrict_union hDisj measurableSet_Ioc, lintegral_add_measure]
    exact (ENNReal.add_lt_top.mpr ⟨hF,hTail⟩).ne
  exact Kyprianou.Ch10.Bridges.reverse_lamperti_recovers_finite_population_at_occupation_time
    Y w r b hrb hPath hFb (fun z hz => (H z hz).1) hMass.ne

