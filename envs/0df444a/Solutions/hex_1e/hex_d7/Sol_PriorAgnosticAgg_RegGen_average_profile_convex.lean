-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_average_profile_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:35:27.668554+00:00
-- url     : https://prove2.me/submissions/5e21530f-90e0-44ae-b15a-5a68f641c9ac

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

/-- **Convex-profile criterion.** If `h : [0,1] → [0,1]` is measurable, satisfies the diagonal band
`|h(x) - x| ≤ |x - 1/2|`, and both `x ↦ x h(x)` and `x ↦ (1-x)(1-h(x))` are convex on `[0,1]`,
then `f(x₁,x₂) = h((x₁+x₂)/2)` is general-minimax (multiplier `φ(x) = 1/2 - h(x)`). -/
theorem RegGen_average_profile_convex_aux (h : ℝ → ℝ) (hm : Measurable h)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ 1)
    (hband : ∀ x ∈ Set.Icc (0:ℝ) 1, (h x - x) ^ 2 ≤ (x - 1 / 2) ^ 2)
    (hc0 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => x * h x))
    (hc1 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * (1 - h x))) :
    RegGen.{u} (fun x₁ x₂ => h ((x₁ + x₂) / 2)) = ((1 / 4 : ℝ) : EReal) := by
  set f : ℝ → ℝ → ℝ := fun x₁ x₂ => h ((x₁ + x₂) / 2) with hf
  have hmid : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, (a + b) / 2 ∈ Set.Icc (0:ℝ) 1 := by
    intro a ha b hb
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hagg : IsAggFn f := fun a ha b hb =>
    ⟨(h01 _ (hmid a ha b hb)).1, (h01 _ (hmid a ha b hb)).2⟩
  have hfm : Measurable (Function.uncurry f) := by
    rw [hf]; unfold Function.uncurry
    exact hm.comp (by fun_prop)
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f (fun x => 1 / 2 - h x) (1 / 2) hagg hfm
    (by fun_prop) ?_ ?_) ?_
  · intro x hx
    obtain ⟨h0, h1⟩ := h01 x hx
    rw [abs_le]; constructor <;> linarith
  · intro a ha b hb
    have hA := hmid a ha b hb
    have hb0 := hband _ hA
    have c0 := hc0.2 ha hb (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have c1 := hc1.2 ha hb (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at c0 c1
    rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring] at c0 c1
    show h ((a + b) / 2) ^ 2 ≤ _ ∧ (1 - h ((a + b) / 2)) ^ 2 ≤ _
    constructor <;> nlinarith
  · have hm2 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hb2 := hband _ hm2
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by
      rw [hf]; simp only []
      rw [show ((1:ℝ) / 2 + 1 / 2) / 2 = 1 / 2 by norm_num]
      norm_num at hb2
      nlinarith [sq_nonneg (h (1 / 2) - 1 / 2)]
    have hd := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hd
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (h : ℝ → ℝ) (hm : Measurable h)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ 1)
    (hband : ∀ x ∈ Set.Icc (0:ℝ) 1, (h x - x) ^ 2 ≤ (x - 1 / 2) ^ 2)
    (hc0 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => x * h x))
    (hc1 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * (1 - h x))) :
    RegGen.{u} (fun x₁ x₂ => h ((x₁ + x₂) / 2)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_average_profile_convex_aux.{u} h hm h01 hband hc0 hc1
