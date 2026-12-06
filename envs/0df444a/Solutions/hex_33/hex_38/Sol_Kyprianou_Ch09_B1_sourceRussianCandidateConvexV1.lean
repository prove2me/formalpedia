-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianCandidateConvexV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:06:20.571698+00:00
-- url     : https://prove2.me/submissions/9d349b8d-c8f0-4fec-a70e-5f6d8a0bd708

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_5b.hex_e1.Thm_Kyprianou_Ch09_B1_convexOnIciOfMonotoneRightDerivV1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
open Kyprianou.Ch09.B1

/-- For a nonincreasing scale gap from a value at most one at the origin
down to a nonnegative value at z, the Russian scale candidate is convex on x≥0. This
does not require identifying it with the actual stopping value. -/
theorem solution (q z : ℝ) (W : ℝ → ℝ)
    (hq : 0 ≤ q) (hz : 0 < z)
    (hW : ContinuousOn W (Ici 0)) (hW0 : 0 ≤ W 0)
    (hC : Continuous (scaleZ q W))
    (hGapM : AntitoneOn (fun y => scaleZ q W y - q * W y) (Icc 0 z))
    (hGapZ : q * W z ≤ scaleZ q W z) :
    ConvexOn ℝ (Ici 0) (fun x => Real.exp x * scaleZ q W (z - x)) := by
  let v : ℝ → ℝ := fun x => Real.exp x * scaleZ q W (z - x)
  let g : ℝ → ℝ := fun y => scaleZ q W y - q * W y
  let D : ℝ → ℝ := fun x => if x < z then Real.exp x * g (z - x) else Real.exp x
  have hzero : scaleZ q W 0 = 1 := by simp [scaleZ]
  have hg0 : g 0 ≤ 1 := by
    dsimp [g]
    rw [hzero]
    exact sub_le_self _ (mul_nonneg hq hW0)
  have hgz : 0 ≤ g z := sub_nonneg.mpr hGapZ
  have hgBounds (y : ℝ) (hy : y ∈ Icc 0 z) : 0 ≤ g y ∧ g y ≤ 1 := by
    have hzI : z ∈ Icc (0 : ℝ) z := ⟨hz.le, le_rfl⟩
    have h0I : (0 : ℝ) ∈ Icc 0 z := ⟨le_rfl, hz.le⟩
    have a := hGapM hy hzI hy.2
    have b := hGapM h0I hy hy.1
    change g z ≤ g y at a
    change g y ≤ g 0 at b
    exact ⟨hgz.trans a, b.trans hg0⟩
  have hDm : MonotoneOn D (Ici 0) := by
    intro x hx y hy hxy
    have he := Real.exp_le_exp.mpr hxy
    by_cases hxa : x < z
    · have hxI : z - x ∈ Icc (0 : ℝ) z := ⟨sub_nonneg.mpr hxa.le, sub_le_self _ hx⟩
      by_cases hya : y < z
      · have hyI : z - y ∈ Icc (0 : ℝ) z := ⟨sub_nonneg.mpr hya.le, sub_le_self _ hy⟩
        have hgxy : g (z - x) ≤ g (z - y) :=
          hGapM hyI hxI (sub_le_sub_left hxy _)
        simp only [D, if_pos hxa, if_pos hya]
        exact mul_le_mul he hgxy (hgBounds _ hxI).1 (Real.exp_nonneg _)
      · simp only [D, if_pos hxa, if_neg hya]
        exact (mul_le_of_le_one_right (Real.exp_nonneg _) (hgBounds _ hxI).2).trans he
    · have hya : ¬ y < z := fun h => hxa (hxy.trans_lt h)
      simpa only [D, if_neg hxa, if_neg hya] using he
  have hvC : Continuous v := by
    dsimp [v]
    fun_prop
  refine convexOnIciOfMonotoneRightDerivV1 0 v D hvC.continuousOn ?_ hDm
  intro x _
  by_cases hxa : x < z
  · let V : ℝ → ℝ := fun y => W (max y 0)
    have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    have hV : Continuous V := hW.comp_continuous hmax (fun y => le_max_right y 0)
    have hP : HasDerivAt (fun u => ∫ y in (0 : ℝ)..u, V y) (W (z-x)) (z-x) := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (hV.intervalIntegrable 0 (z-x)) (hV.stronglyMeasurableAtFilter volume (𝓝 (z-x))) hV.continuousAt
      simpa only [V, max_eq_left (sub_nonneg.mpr hxa.le)] using h
    have hArg : HasDerivAt (fun y : ℝ => z-y) (-1) x := by
      simpa only [id_eq] using (hasDerivAt_id x).const_sub z
    have hZ : HasDerivAt (fun y => scaleZ q W (z-y)) (-(q * W (z-x))) x := by
      have h := ((hP.comp x hArg).const_mul q).add_const 1
      have he : (fun y => scaleZ q W (z-y)) =ᶠ[𝓝 x]
          (fun y => q * (∫ s in (0 : ℝ)..(z-y), V s) + 1) := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        have hn : 0 ≤ z-y := sub_nonneg.mpr hy.le
        have hi : (∫ s in (0 : ℝ)..(z-y), W s) =
            (∫ s in (0 : ℝ)..(z-y), V s) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hn]
          intro s hs
          simp only [V, max_eq_left hs.1]
        simp only [scaleZ, max_eq_left hn, hi, add_comm]
      have hl : HasDerivAt (fun y => q * (∫ s in (0 : ℝ)..(z-y), V s) + 1)
          (-(q * W (z-x))) x := by
        simpa only [Function.comp_def, mul_neg_one, mul_neg, mul_one] using h
      exact hl.congr_of_eventuallyEq he
    have h := (Real.hasDerivAt_exp x).fun_mul hZ
    have h' : HasDerivAt v (D x) x := by
      apply h.congr_deriv
      simp only [D, if_pos hxa, g]
      ring
    exact h'.hasDerivWithinAt
  · have hzx : z ≤ x := le_of_not_gt hxa
    have h := (Real.hasDerivAt_exp x).hasDerivWithinAt (s := Ici x)
    have h' : HasDerivWithinAt v (D x) (Ici x) x := by
      simp only [D, if_neg hxa]
      apply h.congr_of_mem _ (le_refl x)
      intro y hy
      have ha : z-y ≤ 0 := sub_nonpos.mpr (hzx.trans hy)
      simp [v, scaleZ, max_eq_right ha]
    exact h'.mono Ioi_subset_Ici_self
