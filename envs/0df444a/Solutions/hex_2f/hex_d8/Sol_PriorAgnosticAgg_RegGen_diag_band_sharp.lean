-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_diag_band_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:15:24.156331+00:00
-- url     : https://prove2.me/submissions/dfd00bbc-ae7f-44eb-89ee-35462b6229a8

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace BandSharp

lemma clip_sq_le (S : ℝ) : (min 1 (max 0 S)) ^ 2 ≤ S ^ 2 := by
  rcases le_total S 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]; nlinarith [sq_nonneg S]
  · rw [max_eq_right h]
    rcases le_total S 1 with h1 | h1
    · rw [min_eq_right h1]
    · rw [min_eq_left h1]; nlinarith

lemma one_sub_clip_sq_le (S : ℝ) : (1 - min 1 (max 0 S)) ^ 2 ≤ (1 - S) ^ 2 := by
  rcases le_total S 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]; nlinarith
  · rw [max_eq_right h]
    rcases le_total S 1 with h1 | h1
    · rw [min_eq_right h1]
    · rw [min_eq_left h1]; nlinarith [sq_nonneg (1 - S)]

lemma clip_mem (S : ℝ) : min 1 (max 0 S) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

end BandSharp

/-- **The diagonal band is sharp.** The clipped "sum minus one half" aggregator
`f*(x₁,x₂) = min 1 (max 0 (x₁ + x₂ - 1/2))` is general-minimax, and on the diagonal it attains
the universal lower bound `(f(x,x) - x)^2 + x(1-x) ≤ R_Gen(f)` with equality for every
`x ∈ [1/4, 3/4]`. -/
theorem RegGen_diag_band_sharp_aux :
    RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (x₁ + x₂ - 1 / 2))) = ((1 / 4 : ℝ) : EReal) ∧
    (∀ x : ℝ, min 1 (max 0 (x + x - 1 / 2)) = min 1 (max 0 (2 * x - 1 / 2))) ∧
    (∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      (min 1 (max 0 (x + x - 1 / 2)) - x) ^ 2 + x * (1 - x) = 1 / 4) := by
  refine ⟨?_, fun x => by ring_nf, ?_⟩
  · set f : ℝ → ℝ → ℝ := fun x₁ x₂ => min 1 (max 0 (x₁ + x₂ - 1 / 2)) with hf
    have hagg : IsAggFn f := fun a _ b _ => BandSharp.clip_mem _
    have hfm : Measurable (Function.uncurry f) := by
      rw [hf]; unfold Function.uncurry; fun_prop
    refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f (fun x => -2 * (x - 1 / 2)) 1 hagg hfm
      (by fun_prop) ?_ ?_) ?_
    · intro x hx
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    · intro a ha b hb
      constructor
      · have h1 := BandSharp.clip_sq_le (a + b - 1 / 2)
        show (min 1 (max 0 (a + b - 1 / 2))) ^ 2 ≤ _
        nlinarith [sq_nonneg (a - b)]
      · have h1 := BandSharp.one_sub_clip_sq_le (a + b - 1 / 2)
        show (1 - min 1 (max 0 (a + b - 1 / 2))) ^ 2 ≤ _
        nlinarith [sq_nonneg (a - b)]
    · have e : f (1 / 2) (1 / 2) = 1 / 2 := by
        rw [hf]; norm_num
      have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
      rw [e]; norm_num
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (x₁ + x₂ - 1 / 2))) = ((1 / 4 : ℝ) : EReal) ∧
    (∀ x : ℝ, min 1 (max 0 (x + x - 1 / 2)) = min 1 (max 0 (2 * x - 1 / 2))) ∧
    (∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      (min 1 (max 0 (x + x - 1 / 2)) - x) ^ 2 + x * (1 - x) = 1 / 4) :=
  RegGen_diag_band_sharp_aux.{u}
