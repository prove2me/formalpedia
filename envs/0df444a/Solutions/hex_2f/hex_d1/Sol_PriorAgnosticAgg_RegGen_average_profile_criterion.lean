-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_average_profile_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:16:50.646021+00:00
-- url     : https://prove2.me/submissions/652ae5cd-42e0-4369-beff-3dbb80f0f336

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

/-- **A one-variable criterion for aggregators of the average.** Let `h` be measurable and
`0 ≤ c ≤ 2`. If for every `A ∈ [0,1]` the value `h A` lies in `[0,1]` and satisfies
`h(A)^2 ≤ 1/4 + c(A-1/2) + 2c(A-1/2)^2` and `(1-h(A))^2 ≤ 1/4 - c(A-1/2) + 2c(A-1/2)^2`,
then `f(x₁,x₂) = h((x₁+x₂)/2)` is general-minimax. -/
theorem RegGen_average_profile_criterion_aux (h : ℝ → ℝ) (c : ℝ) (hm : Measurable h)
    (c0 : 0 ≤ c) (c2 : c ≤ 2)
    (hh : ∀ A ∈ Set.Icc (0:ℝ) 1, 0 ≤ h A ∧ h A ≤ 1 ∧
      h A ^ 2 ≤ 1 / 4 + c * (A - 1 / 2) + 2 * c * (A - 1 / 2) ^ 2 ∧
      (1 - h A) ^ 2 ≤ 1 / 4 - c * (A - 1 / 2) + 2 * c * (A - 1 / 2) ^ 2) :
    RegGen.{u} (fun x₁ x₂ => h ((x₁ + x₂) / 2)) = ((1 / 4 : ℝ) : EReal) := by
  set f : ℝ → ℝ → ℝ := fun x₁ x₂ => h ((x₁ + x₂) / 2) with hf
  have hmid : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, (a + b) / 2 ∈ Set.Icc (0:ℝ) 1 := by
    intro a ha b hb
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hagg : IsAggFn f := fun a ha b hb =>
    ⟨(hh _ (hmid a ha b hb)).1, (hh _ (hmid a ha b hb)).2.1⟩
  have hfm : Measurable (Function.uncurry f) := by
    rw [hf]; unfold Function.uncurry
    exact hm.comp (by fun_prop)
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f (fun x => -c * (x - 1 / 2)) 1 hagg hfm
    (by fun_prop) ?_ ?_) ?_
  · intro x hx
    rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
  · intro a ha b hb
    obtain ⟨_, _, h1, h2⟩ := hh _ (hmid a ha b hb)
    show h ((a + b) / 2) ^ 2 ≤ _ ∧ (1 - h ((a + b) / 2)) ^ 2 ≤ _
    have hc : 0 ≤ c * (a - b) ^ 2 := mul_nonneg c0 (sq_nonneg _)
    constructor <;> nlinarith
  · have hm2 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨_, _, h1, h2⟩ := hh _ hm2
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by
      rw [hf]; simp only []
      rw [show ((1:ℝ) / 2 + 1 / 2) / 2 = 1 / 2 by norm_num]
      norm_num at h1 h2
      nlinarith
    have hd := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hd
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (h : ℝ → ℝ) (c : ℝ) (hm : Measurable h)
    (c0 : 0 ≤ c) (c2 : c ≤ 2)
    (hh : ∀ A ∈ Set.Icc (0:ℝ) 1, 0 ≤ h A ∧ h A ≤ 1 ∧
      h A ^ 2 ≤ 1 / 4 + c * (A - 1 / 2) + 2 * c * (A - 1 / 2) ^ 2 ∧
      (1 - h A) ^ 2 ≤ 1 / 4 - c * (A - 1 / 2) + 2 * c * (A - 1 / 2) ^ 2) :
    RegGen.{u} (fun x₁ x₂ => h ((x₁ + x₂) / 2)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_average_profile_criterion_aux.{u} h c hm c0 c2 hh
