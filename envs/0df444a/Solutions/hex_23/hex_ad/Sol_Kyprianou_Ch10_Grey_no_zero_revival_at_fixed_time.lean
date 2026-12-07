-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.no_zero_revival_at_fixed_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:06:01.509755+00:00
-- url     : https://prove2.me/submissions/0d40a7a8-5288-4c51-8646-f7bcbedb8738

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_f5.hex_34.Thm_Kyprianou_Ch10_Grey_small_state_observation_bound
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y)
    (hY : HasIdentifiedMechanism Y T) (x t δ : Time) (hδ : 0 < δ) :
    Y.law x {w | (∀ r : Time, Tendsto (fun q : Time => Y.process q w)
      (nhdsWithin r (Ici r)) (nhds (Y.process r w))) ∧
      (∃ r : Time, r < t ∧ Y.process r w = 0) ∧ (δ : Mass) ≤ Y.process t w} = 0 := by
  obtain ⟨u,hu,hL⟩ := hY
  have hcont : ContinuousOn (fun r : ℝ => u r 1) (Icc 0 (t : ℝ)) :=
    fun r hr => ((hu.2 r hr.1 1).2.continuousWithinAt).mono (fun _ hz => hz.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hcont
  have hbound (r : Time) (hr : r ≤ t) : u (r : ℝ) 1 ≤ C :=
    hC ⟨(r : ℝ), ⟨r.coe_nonneg, by exact_mod_cast hr⟩, rfl⟩
  have hCp : 0 ≤ C := (hu.2 0 le_rfl 1).1.trans (by simpa using hbound 0 zero_le)
  let ι := {r : ℚ // Real.toNNReal (r : ℝ) ≤ t}
  let s : ι → Time := fun i => Real.toNNReal (i.1 : ℝ)
  have hs : Monotone s := fun i j hij => Real.toNNReal_mono (by exact_mod_cast (show i.1 ≤ j.1 from hij))
  let E := {w | (∀ r : Time, Tendsto (fun q : Time => Y.process q w)
    (nhdsWithin r (Ici r)) (nhds (Y.process r w))) ∧
    (∃ r : Time, r < t ∧ Y.process r w = 0) ∧ (δ : Mass) ≤ Y.process t w}
  let c := ENNReal.ofReal (1 - Real.exp (-(δ : ℝ)))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast hδ))))).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb (ε : Time) (hε : 0 < ε) :
      Y.law x E * c ≤ ENNReal.ofReal (C * (ε : ℝ)) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hct)).mp
    refine (measure_mono ?_).trans (Kyprianou.Ch10.Grey.small_state_observation_bound
      Y hM u (fun r => (hu.2 r r.coe_nonneg 1).1) hL x t δ ε hδ C hCp hbound s hs (fun i => i.2))
    intro w hw
    obtain ⟨hRc,⟨r,hr,hzr⟩,hδw⟩ := hw
    have hc' := hRc r
    rw [hzr] at hc'
    have hεM : (0 : Mass) < (ε : Mass) := ENNReal.coe_pos.mpr hε
    have hEv := hc'.eventually (gt_mem_nhds hεM)
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp hEv
    let upper : ℝ := min (t : ℝ) ((r : ℝ) + d)
    have hrd : (r : ℝ) < upper := lt_min (by exact_mod_cast hr) (by linarith)
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hrd
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := r.coe_nonneg.trans ha.le
    have haR : (Real.toNNReal (a : ℝ) : ℝ) = a := Real.coe_toNNReal _ ha0
    have hat : Real.toNNReal (a : ℝ) ≤ t := by
      rw [← NNReal.coe_le_coe,haR]
      exact ha'.le.trans (min_le_left _ _)
    let i : ι := ⟨a,hat⟩
    have hiR : (s i : ℝ) = a := haR
    have hir : r ≤ s i := by rw [← NNReal.coe_le_coe,hiR]; exact ha.le
    have hiD : s i ∈ Metric.ball r d := by
      rw [Metric.mem_ball, NNReal.dist_eq, hiR, abs_of_nonneg (sub_nonneg.mpr ha.le)]
      have := ha'.trans_le (min_le_right (t : ℝ) ((r : ℝ) + d))
      linarith
    have hsmall : Y.process (s i) w < (ε : Mass) := hball ⟨hiD,hir⟩
    exact ⟨mem_iUnion.mpr ⟨i,hsmall.le⟩, hδw⟩
  have hlim : Tendsto (fun e : Time => ENNReal.ofReal (C * (e : ℝ)))
      (nhdsWithin 0 (Ioi (0 : Time))) (nhds 0) := by
    have hc0 : Continuous (fun e : Time => ENNReal.ofReal (C * (e : ℝ))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul NNReal.continuous_coe)
    simpa using hc0.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : Time) (Ioi 0) ≤ nhds 0)
  have hzero : Y.law x E * c = 0 := le_antisymm
    (ge_of_tendsto hlim (Filter.mem_of_superset (self_mem_nhdsWithin : Ioi (0 : Time) ∈ nhdsWithin 0 (Ioi 0))
      (fun e he => hb e he))) bot_le
  exact (mul_eq_zero.mp hzero).resolve_right hc
