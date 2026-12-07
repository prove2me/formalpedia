-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.positive_autonomous_ode_on_finite_horizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:51:15.43482+00:00
-- url     : https://prove2.me/submissions/6929f872-3025-4ee2-b546-0569bf740eea

import Theorems.hex_64.hex_57.Thm_Kyprianou_Ch10_LampertiRepair_clipped_ode_trajectory_stays_in_positive_strip
import Theorems.hex_93.hex_b2.Thm_Kyprianou_Ch10_LampertiRepair_bounded_lipschitz_autonomous_ode_on_finite_horizon
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Metric
open scoped NNReal
set_option autoImplicit false

theorem solution
    (f : ℝ → ℝ) (x T B : ℝ) (hx : 0 < x) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hUpper : ∀ z ≥ 0, f z ≤ B*(1+z))
    (hLower : ∀ R > 0, ∃ A ≥ 0, ∀ z ∈ Icc 0 R, -A*z ≤ f z)
    (hLip : ∀ l R : ℝ, 0 < l → l ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc l R)) :
    ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t ∈ Icc 0 T,
      0 < y t ∧ HasDerivWithinAt y (f (y t)) (Icc 0 T) t := by
  let R := (1+x) * Real.exp (B*T)
  have he := Real.one_le_exp_iff.mpr (mul_nonneg hB hT)
  have hR : x < R := by
    have H := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+x by linarith)
    dsimp [R]
    linarith
  obtain ⟨A,hA,hLo⟩ := hLower R (hx.trans hR)
  let l := x * Real.exp (-(A*T)) / 2
  have hl : 0 < l := half_pos (mul_pos hx (Real.exp_pos _))
  have hlE : l < x * Real.exp (-(A*T)) := half_lt_self (mul_pos hx (Real.exp_pos _))
  have hlx : l < x := by
    have H := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hA hT))
    exact hlE.trans_le (by simpa using mul_le_mul_of_nonneg_left H hx.le)
  have hlR : l ≤ R := (hlx.trans hR).le
  obtain ⟨K,hK⟩ := hLip l R hl hlR
  let clip (z : ℝ) := max l (min R z)
  have hC (z) : clip z ∈ Icc l R := ⟨le_max_left _ _,max_le hlR (min_le_left _ _)⟩
  have hClipLip : LipschitzWith 1 clip := by
    simpa [clip] using ((LipschitzWith.id.const_min R).const_max l)
  have hAll : LipschitzWith K (f ∘ clip) := by
    rw [← lipschitzOnWith_univ]
    simpa only [mul_one] using hK.comp hClipLip.lipschitzOnWith (fun z _ => hC z)
  have hNorm : ContinuousOn (fun z => ‖f z‖) (Icc l R) := hK.continuousOn.norm
  obtain ⟨z,hz,hBound⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc l R).Nonempty from ⟨l,le_rfl,hlR⟩) hNorm
  let D := Real.toNNReal ‖f z‖
  have hAllB (a : ℝ) : ‖(f ∘ clip) a‖ ≤ (D : ℝ) := by
    rw [Real.coe_toNNReal _ (norm_nonneg _)]
    exact hBound (hC a)
  obtain ⟨y,hy0,hy⟩ := Kyprianou.Ch10.LampertiRepair.bounded_lipschitz_autonomous_ode_on_finite_horizon (f ∘ clip) K D hAll hAllB x T hT
  have hClip (a : ℝ) (ha : a ∈ Ioo l R) : clip a = a := by
    simp [clip,min_eq_right ha.2.le,max_eq_right ha.1.le]
  have hStrip : ∀ t ∈ Icc 0 T, y t ∈ Ioo l R := by
    apply Kyprianou.Ch10.LampertiRepair.clipped_ode_trajectory_stays_in_positive_strip (f ∘ clip) y x T l R A B hT hA hB hl hx hlE
      (sub_lt_self _ zero_lt_one) hy0 hy
    intro z hz
    change -A*z ≤ f (clip z) ∧ f (clip z) ≤ B*(1+z)
    rw [hClip z hz]
    have hz0 := hl.le.trans hz.1.le
    exact ⟨hLo z ⟨hz0,hz.2.le⟩,hUpper z hz0⟩
  refine ⟨y,hy0,fun t ht => ⟨hl.trans (hStrip t ht).1,?_⟩⟩
  have H := hy t ht
  change HasDerivWithinAt y (f (clip (y t))) (Icc 0 T) t at H
  rwa [hClip (y t) (hStrip t ht)] at H
