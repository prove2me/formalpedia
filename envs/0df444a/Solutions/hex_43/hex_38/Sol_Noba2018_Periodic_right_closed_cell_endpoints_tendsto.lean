-- Prove2me | solution 1 for Noba2018.Periodic.right_closed_cell_endpoints_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:25:08.363893+00:00
-- url     : https://prove2.me/submissions/770f918c-6e0c-4786-bc48-692582f81f66

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem rightMeshIndex_spec (u : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : ∃ k, t ≤ u k) : t ≤ u (rightMeshIndex u t ht) := Nat.find_spec ht

theorem rightMeshIndex_min (u : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : ∃ k, t ≤ u k) {j : ℕ} (hj : j < rightMeshIndex u t ht) : u j < t :=
  lt_of_not_ge (Nat.find_min ht hj)

theorem rightMeshIndex_le (u : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : ∃ k, t ≤ u k) {j : ℕ} (hj : t ≤ u j) : rightMeshIndex u t ht ≤ j :=
  Nat.find_min' ht hj

theorem rightMeshIndex_overshoot
    (u : ℕ → ℝ≥0) (t Δ : ℝ≥0) (ht : ∃ k, t ≤ u k)
    (hZero : u 0 = 0) (hWidth : ∀ i, u (i+1) ≤ u i+Δ) :
    u (rightMeshIndex u t ht) ≤ t+Δ := by
  let k := rightMeshIndex u t ht
  change u k ≤ t+Δ
  by_cases hk : k = 0
  · rw [hk,hZero]
    positivity
  · have hi : k-1 < k := by omega
    have H := (hWidth (k-1)).trans
      (add_le_add_left (rightMeshIndex_min u t ht hi).le Δ)
    have hidx : k-1+1=k := by omega
    simpa only [hidx] using H

theorem rightMeshIndex_epoch_cell
    (u : ℕ → ℝ≥0) (hu : StrictMono u) (hZero : u 0 = 0)
    (t : ℝ≥0) (hpos : 0 < t) (ht : ∃ k, t ≤ u k) :
    let j := rightMeshIndex u t ht - 1
    u j < t ∧ t ≤ u (j+1) ∧
      ∀ i, u i < t → t ≤ u (i+1) → i = j := by
  let k := rightMeshIndex u t ht
  have H := rightMeshIndex_spec u t ht
  have hk : 0 < k := by
    refine Nat.pos_of_ne_zero ?_
    intro h
    change t ≤ u k at H
    rw [h,hZero] at H
    exact (not_le_of_gt hpos) H
  let j := k-1
  have h1 : j+1=k := by dsimp [j]; omega
  change u j < t ∧ t ≤ u (j+1) ∧ _
  refine ⟨rightMeshIndex_min u t ht (by omega),?_,?_⟩
  · rw [h1]
    exact H
  intro i hi ht'
  have hleft : i < k := by
    by_contra! hki
    exact (not_lt_of_ge (H.trans (hu.monotone hki))) hi
  have hright : k ≤ i+1 := rightMeshIndex_le u t ht ht'
  omega

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    (u : ℕ → ℕ → ℝ≥0) (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m)
    (t : ℝ≥0) (k : ℕ → ℕ)
    (h : ∀ m, u m (k m) < t ∧ t ≤ u m (k m+1)) :
    Tendsto (fun m => u m (k m)) atTop (𝓝[<] t) ∧
      Tendsto (fun m => u m (k m+1)) atTop (𝓝[Ici t] t) := by
  have hleft (m : ℕ) : dist (u m (k m)) t ≤ (Δ m : ℝ) := by
    rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.2 (h m).1.le))]
    have H := NNReal.coe_le_coe.2 ((h m).2.trans (hWidth m (k m)))
    push_cast at H
    linarith
  have hright (m : ℕ) : dist (u m (k m+1)) t ≤ (Δ m : ℝ) := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 (h m).2))]
    have H := NNReal.coe_le_coe.2 (hWidth m (k m))
    have ht := NNReal.coe_le_coe.2 (h m).1.le
    push_cast at H
    linarith
  have hd : Tendsto (fun m => (Δ m : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hΔ
  constructor
  · apply tendsto_nhdsWithin_iff.2
    refine ⟨Metric.tendsto_nhds.2 ?_, Eventually.of_forall fun m => (h m).1⟩
    intro ε hε
    filter_upwards [hd.eventually (Iio_mem_nhds hε)] with m hm
    exact (hleft m).trans_lt hm
  · apply tendsto_nhdsWithin_iff.2
    refine ⟨Metric.tendsto_nhds.2 ?_, Eventually.of_forall fun m => (h m).2⟩
    intro ε hε
    filter_upwards [hd.eventually (Iio_mem_nhds hε)] with m hm
    exact (hright m).trans_lt hm
