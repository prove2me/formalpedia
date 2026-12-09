-- Prove2me | solution 1 for GlobalTheory.MBLow.Cl.FJD.termwise
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:40:27.083988+00:00
-- url     : https://prove2.me/submissions/aefc3799-fb9e-445d-a220-d850bab47dea

import Mathlib
set_option autoImplicit false

open Metric in
theorem solution {J E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : J → E → ℂ} {F : E → ℂ}
    (hf : ∀ i, Differentiable ℂ (f i)) (hF : Differentiable ℂ F) (hs : ∀ Z, ∑' i, f i Z = F Z) (Z W : E)
    {u : J → ℝ} (hu : Summable u) (hb : ∀ i (s : ℂ), ‖s‖ ≤ 2 → ‖f i (Z + s • W)‖ ≤ u i) :
    (Summable fun i => ‖fderiv ℂ (f i) Z W‖) ∧ ∑' i, fderiv ℂ (f i) Z W = fderiv ℂ F Z W := by
  set g : J → ℂ → ℂ := fun i s => f i (Z + s • W) with hg
  have hline : Differentiable ℂ (fun s : ℂ => Z + s • W) :=
    (differentiable_const Z).add (differentiable_id.smul_const W)
  have hgd : ∀ i, Differentiable ℂ (g i) := fun i => (hf i).comp hline
  have hderiv_line : ∀ (h : E → ℂ), Differentiable ℂ h → deriv (fun s : ℂ => h (Z + s • W)) 0 = fderiv ℂ h Z W := by
    intro h hh
    have h1 : HasDerivAt (fun s : ℂ => Z + s • W) W 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const W).const_add Z
    have h2 := (hh (Z + (0:ℂ) • W)).hasFDerivAt.comp_hasDerivAt (0:ℂ) h1
    rw [zero_smul, add_zero] at h2
    exact h2.deriv
  have hcauchy : ∀ i, ‖deriv (g i) 0‖ ≤ u i / 2 := by
    intro i
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    · exact (hgd i).diffContOnCl
    · intro z hz
      apply hb
      rw [mem_sphere_zero_iff_norm] at hz
      exact hz.le
  have hsum : HasSum (fun i => deriv (g i) 0) (deriv (fun w : ℂ => ∑' i, g i w) 0) :=
    Complex.hasSum_deriv_of_summable_norm hu (fun i => (hgd i).differentiableOn) isOpen_ball
      (fun i w hw => hb i w (by rw [mem_ball_zero_iff] at hw; exact hw.le)) (mem_ball_self (by norm_num))
  have hg' : ∀ i, deriv (g i) 0 = fderiv ℂ (f i) Z W := fun i => hderiv_line (f i) (hf i)
  have hG : (fun w : ℂ => ∑' i, g i w) = fun s => F (Z + s • W) := by
    funext s; exact hs _
  rw [hG, hderiv_line F hF] at hsum
  simp only [hg'] at hsum hcauchy
  refine ⟨?_, hsum.tsum_eq⟩
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _) hcauchy (hu.div_const 2)
