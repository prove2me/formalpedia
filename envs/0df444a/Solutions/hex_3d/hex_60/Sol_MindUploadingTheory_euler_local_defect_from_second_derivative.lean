-- Prove2me | solution 1 for MindUploadingTheory.euler_local_defect_from_second_derivative
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:49:36.751172+00:00
-- url     : https://prove2.me/submissions/e9f8a286-9c62-4f10-91d8-47492b1e36f1

import Mathlib

theorem solution
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u du ddu : ℝ → E) (t h M : ℝ) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hu : Continuous u) (hdu : Continuous du)
    (hd1 : ∀ s ∈ Set.Icc t (t+h), HasDerivAt u (du s) s)
    (hd2 : ∀ s ∈ Set.Icc t (t+h), HasDerivAt du (ddu s) s)
    (hbound : ∀ s ∈ Set.Icc t (t+h), ‖ddu s‖ ≤ M) :
    ‖u (t+h) - u t - h • du t‖ ≤ M*h^2/2 := by
  have mem : ∀ s ∈ Set.Icc (0:ℝ) h, t + s ∈ Set.Icc t (t+h) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hshift : ∀ (g g' : ℝ → E) (s : ℝ), HasDerivAt g (g' (t+s)) (t+s) → HasDerivAt (fun r => g (t + r)) (g' (t+s)) s := by
    intro g g' s hs
    exact hs.comp_const_add t s
  have step1 : ∀ s ∈ Set.Icc (0:ℝ) h, ‖du (t+s) - du t‖ ≤ M * s := by
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := h)
      (f := fun s => du (t+s) - du t) (f' := fun s => ddu (t+s)) (B := fun s => M * s) (B' := fun _ => M)
      (by exact (hdu.comp (continuous_const.add continuous_id)).sub continuous_const |>.continuousOn)
      (fun s hs => ((hshift du ddu s (hd2 _ (mem s ⟨hs.1, hs.2.le⟩))).sub_const (du t)).hasDerivWithinAt)
      (by simp)
      (fun s => by simpa using ((hasDerivAt_id s).const_mul M))
      (fun s hs => hbound _ (mem s ⟨hs.1, hs.2.le⟩))
    exact this
  have step2 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := h)
      (f := fun s => u (t+s) - u t - s • du t) (f' := fun s => du (t+s) - du t) (B := fun s => M * s^2 / 2) (B' := fun s => M * s)
      (by exact (((hu.comp (continuous_const.add continuous_id)).sub continuous_const).sub (continuous_id.smul continuous_const)).continuousOn)
      (fun s hs => ((((hshift u du s (hd1 _ (mem s ⟨hs.1, hs.2.le⟩))).sub_const (u t)).sub ((hasDerivAt_id s).smul_const (du t))).congr_deriv (by simp)).hasDerivWithinAt)
      (by simp)
      (fun s => by
        have := (((hasDerivAt_id s).pow 2).const_mul M).div_const 2
        refine (this.congr_deriv ?_)
        simp; ring)
      (fun s hs => step1 s ⟨hs.1, hs.2.le⟩)
  have := step2 (x := h) ⟨hh, le_rfl⟩
  simpa using this
