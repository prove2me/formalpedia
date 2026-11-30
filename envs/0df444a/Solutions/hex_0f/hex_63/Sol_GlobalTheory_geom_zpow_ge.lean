-- Prove2me | solution 1 for GlobalTheory.geom_zpow_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:16:48.101677+00:00
-- url     : https://prove2.me/submissions/eb9b772b-2635-4d1e-94fe-75aff9e3d159

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
namespace GlobalTheory
theorem _root_.solution (a : ℤ) (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    Summable (fun k : ℤ => ‖if a ≤ k then r ^ k else 0‖) ∧
      HasSum (fun k : ℤ => if a ≤ k then r ^ k else 0) (r ^ a * (1 - r)⁻¹) := by
  have hinj : Function.Injective (fun n : ℕ => a + (n : ℤ)) := by
    intro m n h; simpa using h
  have hout : ∀ k : ℤ, k ∉ Set.range (fun n : ℕ => a + (n : ℤ)) → ¬ a ≤ k := by
    intro k hk hak
    exact hk ⟨(k - a).toNat, by simp [Int.toNat_of_nonneg (sub_nonneg.2 hak)]⟩
  have hcomp : ∀ n : ℕ, (if a ≤ a + (n : ℤ) then r ^ (a + (n : ℤ)) else 0) = r ^ a * r ^ n := by
    intro n
    rw [if_pos (by omega), zpow_add₀ hr0, zpow_natCast]
  constructor
  · rw [← hinj.summable_iff (fun k hk => by simp [hout k hk])]
    have : Summable fun n : ℕ => ‖r‖ ^ a * ‖r‖ ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left _
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, hcomp, norm_mul, norm_zpow, norm_pow]
  · rw [← hinj.hasSum_iff (fun k hk => by simp [hout k hk])]
    have := (hasSum_geometric_of_norm_lt_one hr).mul_left (r ^ a)
    refine this.congr_fun fun n => ?_
    simp only [Function.comp_apply, hcomp]
end GlobalTheory
