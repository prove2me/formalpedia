-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.right_continuous_rational_escape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:20:14.174468+00:00
-- url     : https://prove2.me/submissions/04cb3cfe-46fa-432f-a718-ec5bc5139d34

import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    (Z : ℝ≥0 → ℝ) (hZ : ∀ t, ContinuousWithinAt Z (Ici t) t)
    (h : ∀ b : ℕ, ∃ q : ℚ, 0 < q ∧ ∀ r : ℚ, q ≤ r →
      (b : ℝ) < Z (Real.toNNReal (r : ℝ))) :
    Tendsto Z atTop atTop := by
  refine tendsto_atTop.2 (fun b => eventually_atTop.2 ?_)
  obtain ⟨n,hn⟩ := exists_nat_gt b
  obtain ⟨q,hq,hr⟩ := h n
  let t₀ := Real.toNNReal (q : ℝ)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have ht₀ : (t₀ : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqR.le
  refine ⟨t₀,fun t ht => ?_⟩
  by_contra ht'
  have hlt : Z t < (n : ℝ) := (lt_of_not_ge ht').trans hn
  obtain ⟨r,_,htr,hR⟩ := Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational Z hZ t _ isOpen_Iio hlt
  have hqr : q ≤ r := by
    have hh : (q : ℝ) ≤ (r : ℝ) := ht₀ ▸ (NNReal.coe_le_coe.mpr ht).trans htr.le
    exact_mod_cast hh
  exact (not_lt_of_ge (hr r hqr).le) hR

