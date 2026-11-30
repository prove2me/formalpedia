-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_losses_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:09.691935+00:00
-- url     : https://prove2.me/submissions/44cc9e36-9c61-4f51-92f0-ba62f94ad1cb

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

open MinimaxAltRegret.Main in
theorem solution (φ δ : ℝ) (hδ : 0 < δ) :
    Continuous (diskH1 φ) ∧ ConvexOn ℝ unitDisk (diskH1 φ) ∧
      (∀ x ∈ unitDisk, diskH1 φ x ∈ Set.Icc (0 : ℝ) 1) ∧
    Continuous (diskH2 φ δ) ∧ ConvexOn ℝ unitDisk (diskH2 φ δ) ∧
      (∀ x ∈ unitDisk, diskH2 φ δ x ∈ Set.Icc (0 : ℝ) 1) := by
  have hconv : Convex ℝ unitDisk := by
    have : unitDisk = Metric.closedBall (0 : Point 2) 1 := by
      ext x; simp [unitDisk, Metric.mem_closedBall, dist_zero_right]
    rw [this]; exact convex_closedBall _ _
  have hw : ‖diskDir φ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [diskDir, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  -- bounds on the inner product
  have hin : ∀ x ∈ unitDisk, |inner ℝ (diskDir φ) x| ≤ 1 := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := hx
    calc |inner ℝ (diskDir φ) x| ≤ ‖diskDir φ‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 := by rw [hw]; nlinarith [norm_nonneg x]
  -- the linear map
  set L : Point 2 →ₗ[ℝ] ℝ := innerₛₗ ℝ (diskDir φ) with hL
  have hcontI : Continuous (fun x : Point 2 => inner ℝ (diskDir φ) x) :=
    continuous_const.inner continuous_id
  have hH1 : diskH1 φ = fun x => (1 - inner ℝ (diskDir φ) x) / 2 := rfl
  have hconvH1 : ConvexOn ℝ unitDisk (diskH1 φ) := by
    refine ⟨hconv, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [diskH1, smul_eq_mul, inner_add_right, inner_smul_right]
    have : (1 : ℝ) = a + b := hab.symm
    nlinarith
  have hconvA : ConvexOn ℝ unitDisk (fun x : Point 2 => 1 - (1 - inner ℝ (diskDir φ) x) / δ) := by
    refine ⟨hconv, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul, inner_add_right, inner_smul_right]
    apply le_of_eq
    obtain rfl : b = 1 - a := by linarith
    field_simp
    ring
  have hconvH2 : ConvexOn ℝ unitDisk (diskH2 φ δ) := by
    refine ⟨hconv, ?_⟩
    intro x hx y hy a b ha hb hab
    have h1 := hconvA.2 hx hy ha hb hab
    simp only [diskH2, smul_eq_mul] at h1 ⊢
    have m1 := le_max_left (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0
    have m2 := le_max_right (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0
    have m3 := le_max_left (1 - (1 - inner ℝ (diskDir φ) y) / δ) 0
    have m4 := le_max_right (1 - (1 - inner ℝ (diskDir φ) y) / δ) 0
    have : max (1 - (1 - inner ℝ (diskDir φ) (a • x + b • y)) / δ) 0 ≤
        a * max (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0 +
          b * max (1 - (1 - inner ℝ (diskDir φ) y) / δ) 0 := by
      apply max_le
      · nlinarith
      · nlinarith
    nlinarith
  refine ⟨?_, hconvH1, ?_, ?_, hconvH2, ?_⟩
  · rw [hH1]; fun_prop
  · intro x hx
    have := abs_le.mp (hin x hx)
    simp only [diskH1, Set.mem_Icc]
    constructor <;> linarith
  · unfold diskH2; fun_prop
  · intro x hx
    have := abs_le.mp (hin x hx)
    simp only [diskH2, Set.mem_Icc]
    have h1 : 0 ≤ (1 - inner ℝ (diskDir φ) x) / δ := div_nonneg (by linarith) hδ.le
    constructor
    · have := le_max_right (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0
      linarith
    · have : max (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0 ≤ 1 := max_le (by linarith) (by norm_num)
      linarith
