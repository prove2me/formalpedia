-- Prove2me | solution 1 for InfoBargaining.Monotone.eq2_surplus_mono_alpha
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:56.678175+00:00
-- url     : https://prove2.me/submissions/fdc47529-6d15-4f64-a6eb-640cdadce093

import Mathlib
import Definitions.hex_6a.hex_be.Def_InfoBargaining_Monotone_Setting

open InfoBargaining.Monotone MeasureTheory

theorem solution (M : Model) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∫ w, M.postMean α w ∂M.μ = M.uhat) ∧
    ∀ c : ℝ, MonotoneOn (fun α => M.A α c) (Set.Ioo (0 : ℝ) 1) := by
  have hmean (α : ℝ) : ∫ w, M.postMean α w ∂M.μ = M.uhat := by
    unfold Model.postMean
    rw [integral_add (M.integrable.const_mul α) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    unfold Model.uhat
    ring
  refine ⟨fun α _ => hmean α, ?_⟩
  intro c a ha b hb hab
  have hi (t : ℝ) : Integrable (M.postMean t) M.μ :=
    (M.integrable.const_mul t).add (integrable_const ((1 - t) * M.uhat))
  have hs (t : ℝ) : Integrable (fun w => M.postMean t w - c) M.μ :=
    (hi t).sub (integrable_const c)
  have hbase : max (M.uhat - c) 0 ≤ M.A b c := by
    refine max_le ?_ (integral_nonneg fun w => le_max_right _ _)
    calc
      M.uhat - c = ∫ w, M.postMean b w - c ∂M.μ := by
        rw [integral_sub (hi b) (integrable_const c), hmean, integral_const,
          probReal_univ, one_smul]
      _ ≤ M.A b c := integral_mono (hs b) (hs b).pos_part fun w => le_max_left _ _
  have hdiff := sub_nonneg.mpr hab
  have hpoint (w : ℝ) :
      b * max (M.postMean a w - c) 0 ≤
        a * max (M.postMean b w - c) 0 + (b - a) * max (M.uhat - c) 0 := by
    rw [mul_max_of_nonneg _ _ hb.1.le, mul_zero]
    refine max_le ?_ (add_nonneg (mul_nonneg ha.1.le (le_max_right _ _))
      (mul_nonneg hdiff (le_max_right _ _)))
    calc
      b * (M.postMean a w - c) =
          a * (M.postMean b w - c) + (b - a) * (M.uhat - c) := by
        unfold Model.postMean
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.1.le)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hdiff)
  apply le_of_mul_le_mul_left _ hb.1
  calc
    b * M.A a c = ∫ w, b * max (M.postMean a w - c) 0 ∂M.μ :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ w, a * max (M.postMean b w - c) 0 + (b - a) * max (M.uhat - c) 0 ∂M.μ :=
      integral_mono ((hs a).pos_part.const_mul b)
        (((hs b).pos_part.const_mul a).add (integrable_const _)) hpoint
    _ = a * M.A b c + (b - a) * max (M.uhat - c) 0 := by
      rw [integral_add ((hs b).pos_part.const_mul a) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      rfl
    _ ≤ a * M.A b c + (b - a) * M.A b c :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase hdiff)
    _ = b * M.A b c := by ring
