-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.positive_right_path_extends_finite_reciprocal_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:56:00.067019+00:00
-- url     : https://prove2.me/submissions/b47830e0-d4c4-4eb8-ac67-94f25fb3ed08

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (X : Time → ℝ) (b : Time)
    (hX : ContinuousWithinAt X (Ici b) b) (hb : 0 < X b)
    (hFin : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤) :
    ∃ c : Time, b < c ∧ Clock.reciprocal (fun t (_ : Unit) => X t) () c ≠ ⊤ := by
  let k := X b / 2
  have hk : 0 < k := half_pos hb
  have H := hX.tendsto.eventually (Ioi_mem_nhds (half_lt_self hb))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhdsWithin_iff.mp H
  let δ : Time := ⟨ε / 2, (half_pos hε).le⟩
  let c := b+δ
  have hδ : 0 < δ := half_pos hε
  have hbc : b < c := lt_add_of_pos_right _ hδ
  have hLower (s : Time) (h1 : b ≤ s) (h2 : s ≤ c) : k < X s := by
    refine hBall ⟨?_,h1⟩
    rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h1))]
    have hC := NNReal.coe_le_coe.mpr h2
    change (s : ℝ) ≤ (c : ℝ) at hC
    rw [show (c : ℝ) = (b : ℝ) + ε / 2 by rfl] at hC
    linarith
  let f (r : ℝ) := Clock.positiveReciprocal (X (Real.toNNReal r))
  let C := ENNReal.ofReal k⁻¹
  have hBound (r : ℝ) (hr : r ∈ Ioc (b : ℝ) (c : ℝ)) : f r ≤ C := by
    have hr0 : 0 ≤ r := b.coe_nonneg.trans hr.1.le
    have hp := hLower (Real.toNNReal r)
      (NNReal.coe_le_coe.mp (by simpa only [Real.coe_toNNReal _ hr0] using hr.1.le))
      (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    have hpos : 0 < X (Real.toNNReal r) := hk.trans hp
    simp only [f,Clock.positiveReciprocal,hpos,if_true,C]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hk hp.le)
  have hInt : (∫⁻ r in Ioc (b : ℝ) (c : ℝ), f r) < ⊤ := by
    apply lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => C) measurableSet_Ioc hBound)
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hSplit : Icc (0 : ℝ) (c : ℝ) = Icc 0 (b : ℝ) ∪ Ioc (b : ℝ) (c : ℝ) := by
    ext r
    constructor
    · intro hr
      by_cases h : r ≤ (b : ℝ)
      · exact Or.inl ⟨hr.1,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,hr.2⟩
    · rintro (hr | hr)
      · exact ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr hbc.le)⟩
      · exact ⟨b.coe_nonneg.trans hr.1.le,hr.2⟩
  refine ⟨c,hbc,?_⟩
  change (∫⁻ r in Icc (0 : ℝ) (c : ℝ), f r) ≠ ⊤
  rw [hSplit,lintegral_union measurableSet_Ioc]
  · exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hFin,hInt⟩).ne
  · exact disjoint_left.mpr (fun z hz h'z => h'z.1.not_ge hz.2)
