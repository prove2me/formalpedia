-- Prove2me | solution 1 for AccelMM.BTMap.Supplement.theorem_7_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:03.946664+00:00
-- url     : https://prove2.me/submissions/b3355405-ad84-4a76-b2fe-d178a1485053

import Mathlib
import Definitions.hex_d1.hex_b6.Def_AccelMM_BTMap_Framework

open AccelMM
open AccelMM.BTMap

/-- Theorem 7.1, arXiv:1901.00150v3, p. 19 (corrected): the first-order-surrogate MM rate.
`g` is a first-order surrogate of `f` on `Xμ` with parameter `μ₀` in the paper's §7.6 sense:
a majorant surrogate whose error `g(·; y) − f` is differentiable and `μ₀`-smooth on `Xμ`
for every base point `y ∈ Xμ`. The segment `[x*, x]` is assumed to lie in `Xμ`; without it
the printed theorem is false (see the Formalization Note). -/
theorem solution {n : ℕ} (f : E n → ℝ) (g : E n → E n → ℝ)
    (Xμ Xγ : Set (E n)) (μ₀ γ : ℝ) (xstar x xnext : E n)
    (hμ₀ : 0 < μ₀) (hγ : 0 < γ)
    (hXγ : Convex ℝ Xγ)
    (hfd : ∀ u ∈ Xγ, DifferentiableAt ℝ f u)
    (hsc : StronglyConvexOn f Xγ γ)
    (hmin : ∀ z, f xstar ≤ f z)
    (hxstar : xstar ∈ Xγ)
    (hmajorant : IsMajorant g f)
    (herrd : ∀ y ∈ Xμ, ∀ u ∈ Xμ, DifferentiableAt ℝ (fun v => g v y - f v) u)
    (herr : ∀ y ∈ Xμ, SmoothOn (fun v => g v y - f v) Xμ μ₀)
    (hstep : ∀ z, g xnext x ≤ g z x)
    (hx : x ∈ Xγ) (hxnext : xnext ∈ Xμ)
    (hseg : segment ℝ xstar x ⊆ Xμ) :
    f xnext - f xstar ≤
      (if 2 * μ₀ < γ then μ₀ / γ else 1 - γ / (4 * μ₀)) * (f x - f xstar) := by
        classical
        set d : E n := xstar - x with hd
        have hxμ : x ∈ Xμ := hseg (right_mem_segment ℝ xstar x)
        set h : E n → ℝ := fun v => g v x - f v with hh
        have hdiff : ∀ u ∈ Xμ, DifferentiableAt ℝ h u := herrd x hxμ
        have hsm : SmoothOn h Xμ μ₀ := herr x hxμ
        have hnonneg : ∀ v, 0 ≤ h v := fun v => sub_nonneg.2 (hmajorant v x).1
        have hzero : h x = 0 := sub_eq_zero.2 (hmajorant x x).2.symm
        have hgradh : gradient h x = 0 := by
          have hm : IsLocalMin h x := Filter.Eventually.of_forall (fun v => by
            show h x ≤ h v
            rw [hzero]; exact hnonneg v)
          simp [gradient, hm.fderiv_eq_zero]
        have hgradf : gradient f xstar = 0 := by
          have hm : IsLocalMin f xstar := Filter.Eventually.of_forall (fun v => hmin v)
          simp [gradient, hm.fderiv_eq_zero]
        have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • d ∈ segment ℝ xstar x := by
          intro t h0 h1
          refine ⟨t, 1 - t, h0, by linarith, by ring, ?_⟩
          rw [hd]; module
        -- quadratic bound of the error
        have hquad : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → h (x + α • d) ≤ μ₀ / 2 * α ^ 2 * ‖d‖ ^ 2 := by
          intro α hα0 hα1
          have hder : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
              HasDerivAt (fun s : ℝ => h (x + s • d) - μ₀ / 2 * s ^ 2 * ‖d‖ ^ 2)
                (inner ℝ (gradient h (x + t • d)) d - μ₀ * t * ‖d‖ ^ 2) t := by
            intro t h0 h1
            have hg := (hdiff _ (hseg (hmem t h0 h1))).hasGradientAt.hasFDerivAt
            have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
              simpa using ((hasDerivAt_id t).smul_const d).const_add x
            have hc := hg.comp_hasDerivAt t hl
            have hq : HasDerivAt (fun s : ℝ => μ₀ / 2 * s ^ 2 * ‖d‖ ^ 2) (μ₀ * t * ‖d‖ ^ 2) t := by
              have := (((hasDerivAt_id t).pow 2).const_mul (μ₀ / 2)).mul_const (‖d‖ ^ 2)
              refine this.congr_deriv ?_
              simp only [id, Nat.cast_ofNat]; ring
            refine (hc.sub hq).congr_deriv ?_
            simp
          have hanti : AntitoneOn (fun s : ℝ => h (x + s • d) - μ₀ / 2 * s ^ 2 * ‖d‖ ^ 2)
              (Set.Icc (0:ℝ) 1) := by
            apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
            · intro t ht
              exact (hder t ht.1 ht.2).continuousAt.continuousWithinAt
            · intro t ht
              rw [interior_Icc] at ht
              exact (hder t ht.1.le ht.2.le).differentiableAt.differentiableWithinAt
            · intro t ht
              rw [interior_Icc] at ht
              rw [(hder t ht.1.le ht.2.le).deriv]
              have hs := hsm _ (hseg (hmem t ht.1.le ht.2.le)) x hxμ
              rw [hgradh, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hs
              have hi := real_inner_le_norm (gradient h (x + t • d)) d
              nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg d)]
          have := hanti (Set.left_mem_Icc.2 zero_le_one) ⟨hα0, hα1⟩ hα0
          simp only [zero_smul, add_zero, hzero] at this
          nlinarith [this]
        have hD : γ / 2 * ‖d‖ ^ 2 ≤ f x - f xstar := by
          have := hsc xstar hxstar x hx
          rw [hgradf, inner_zero_left] at this
          linarith
        have hconv : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
            f (x + α • d) ≤ α * f xstar + (1 - α) * f x := by
          intro α h0 h1
          have hz : x + α • d ∈ Xγ := hXγ.segment_subset hxstar hx (hmem α h0 h1)
          have e1 := hsc _ hz x hx
          have e2 := hsc _ hz xstar hxstar
          have r1 : x + α • d - x = α • d := by abel
          have r2 : x + α • d - xstar = (-(1 - α)) • d := by rw [hd]; module
          rw [r1, inner_smul_right] at e1
          rw [r2, inner_smul_right] at e2
          have p1 : 0 ≤ γ / 2 * ‖α • d‖ ^ 2 := by positivity
          have p2 : 0 ≤ γ / 2 * ‖(-(1 - α)) • d‖ ^ 2 := by positivity
          have e1' : f (x + α • d) - f x ≤ α * inner ℝ (gradient f (x + α • d)) d := by linarith
          have e2' : f (x + α • d) - f xstar ≤ -(1 - α) * inner ℝ (gradient f (x + α • d)) d := by
            linarith
          nlinarith [mul_le_mul_of_nonneg_left e1' (sub_nonneg.2 h1),
            mul_le_mul_of_nonneg_left e2' h0]
        have hmain : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
            f xnext - f xstar ≤ (1 - α + μ₀ / γ * α ^ 2) * (f x - f xstar) := by
          intro α h0 h1
          have a1 := (hmajorant xnext x).1
          have a2 := hstep (x + α • d)
          have a3 : g (x + α • d) x - f (x + α • d) ≤ _ := hquad α h0 h1
          have a4 := hconv α h0 h1
          have a5 : μ₀ / 2 * α ^ 2 * ‖d‖ ^ 2 ≤ μ₀ / γ * α ^ 2 * (f x - f xstar) := by
            have := mul_le_mul_of_nonneg_left hD (show 0 ≤ μ₀ / γ * α ^ 2 by positivity)
            calc _ = μ₀ / γ * α ^ 2 * (γ / 2 * ‖d‖ ^ 2) := by field_simp
              _ ≤ _ := this
          nlinarith
        split_ifs with hc
        · have := hmain 1 zero_le_one le_rfl
          simpa using this
        · have hle : γ / (2 * μ₀) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact not_lt.1 hc
          have := hmain (γ / (2 * μ₀)) (by positivity) hle
          have e : 1 - γ / (2 * μ₀) + μ₀ / γ * (γ / (2 * μ₀)) ^ 2 = 1 - γ / (4 * μ₀) := by
            field_simp; ring
          rwa [e] at this
