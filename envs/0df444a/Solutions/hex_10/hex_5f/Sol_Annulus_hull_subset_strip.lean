-- Prove2me | solution 1 for Annulus.hull_subset_strip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:34.618132+00:00
-- url     : https://prove2.me/submissions/6984ef8f-ec8b-42c2-a8a1-30771e81c3c6

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Theorems.hex_c5.hex_cc.Thm_Annulus_mem_chord
public import Theorems.hex_94.hex_e3.Thm_Annulus_chord_subset_strip
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {P Q : Plank} {c : Plane} (hcP : c ∈ chord P) (hcQ : c ∈ chord Q) :
    hull P Q ⊆ closedBall 0 kRho ∩
      {x | |inner ℝ x P.n - P.mid| ≤ 2 * kRho * |inner ℝ (J P.n) Q.n|} := by
  refine convexHull_min ?_ ((convex_closedBall _ _).inter ?_)
  · rintro x (hx | hx)
    · rw [mem_chord] at hx
      refine ⟨by simpa using hx.2, ?_⟩
      simp only [mem_setOf_eq, hx.1, sub_self, abs_zero]
      exact mul_nonneg (by linarith [kRho_pos]) (abs_nonneg _)
    · refine ⟨by rw [mem_chord] at hx; simpa using hx.2, ?_⟩
      exact chord_subset_strip hcP.1 hcQ hx
  · intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq] at hx hy ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have : a * inner ℝ x P.n + b * inner ℝ y P.n - P.mid =
        a * (inner ℝ x P.n - P.mid) + b * (inner ℝ y P.n - P.mid) := by
      linear_combination P.mid * hab
    rw [this]
    calc |a * (inner ℝ x P.n - P.mid) + b * (inner ℝ y P.n - P.mid)|
        ≤ a * |inner ℝ x P.n - P.mid| + b * |inner ℝ y P.n - P.mid| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (2 * kRho * |inner ℝ (J P.n) Q.n|) + b * (2 * kRho * |inner ℝ (J P.n) Q.n|) := by
          gcongr
      _ = _ := by rw [← add_mul, hab, one_mul]
end Annulus
