-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.countable_population_low_then_high_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:58:51.555838+00:00
-- url     : https://prove2.me/submissions/a40d99b5-6c75-4947-910d-58a42ccb1afd

import Theorems.hex_a9.hex_39.Thm_Kyprianou_Ch10_LampertiRepair_finite_population_low_then_high_bound
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x U a e : Time) (τ : ℕ → Time)
    (hU : ∀ i, τ i ≤ U)
    (hBounds : ∀ i, (1/2 : Time) ≤ (u ((U-τ i : Time) : ℝ) 1).toNNReal ∧
      (u ((U-τ i : Time) : ℝ) 1).toNNReal ≤ 2) :
    ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) *
      Y.law x {w | ∃ i j : ℕ, τ j < τ i ∧
        Y.process (τ j) w ≤ (e : Mass) ∧ (a : Mass) ≤ Y.process (τ i) w}
      ≤ ENNReal.ofReal (2*(e : ℝ)) := by
  let L := ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2)))
  let E (n : ℕ) := {w | ∃ i j : ℕ, i ≤ n ∧ j ≤ n ∧ τ j < τ i ∧
    Y.process (τ j) w ≤ (e : Mass) ∧ (a : Mass) ≤ Y.process (τ i) w}
  have hMono : Monotone E := by
    intro m n h w hw
    obtain ⟨i,j,hi,hj,ht,hLow,hHigh⟩ := hw
    exact ⟨i,j,hi.trans h,hj.trans h,ht,hLow,hHigh⟩
  have hEq : {w | ∃ i j : ℕ, τ j < τ i ∧
        Y.process (τ j) w ≤ (e : Mass) ∧ (a : Mass) ≤ Y.process (τ i) w} = ⋃ n, E n := by
    ext w
    constructor
    · rintro ⟨i,j,ht,hLow,hHigh⟩
      exact mem_iUnion.mpr ⟨max i j,i,j,le_max_left _ _,le_max_right _ _,ht,hLow,hHigh⟩
    · intro hw
      obtain ⟨n,i,j,_,_,ht,hLow,hHigh⟩ := mem_iUnion.mp hw
      exact ⟨i,j,ht,hLow,hHigh⟩
  rw [hEq,hMono.measure_iUnion,ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  let S := (Finset.range (n+1)).image τ
  let t := S.orderEmbOfFin rfl
  have ht (i : Fin S.card) : ∃ k, t i = τ k := by
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem rfl i)
    exact ⟨k,hk.symm⟩
  have hBnd := Kyprianou.Ch10.LampertiRepair.finite_population_low_then_high_bound Y hB hM u hLap x U a e t
    t.monotone (fun i => (ht i).elim (fun k hk => hk.symm ▸ hU k))
    (fun i => (ht i).elim (fun k hk => hk.symm ▸ hBounds k))
  refine (mul_le_mul' le_rfl (measure_mono ?_)).trans hBnd
  rintro w ⟨i,j,hi,hj,hij,hLow,hHigh⟩
  have hiS : τ i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩
  have hjS : τ j ∈ S := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩
  have hRange : Set.range t = S := S.range_orderEmbOfFin rfl
  obtain ⟨a,ha⟩ := (show τ i ∈ Set.range t by rw [hRange]; exact hiS)
  obtain ⟨b,hb⟩ := (show τ j ∈ Set.range t by rw [hRange]; exact hjS)
  exact ⟨a,b,t.lt_iff_lt.mp (by simpa only [ha,hb] using hij),by simpa only [hb] using hLow,
    by simpa only [ha] using hHigh⟩
