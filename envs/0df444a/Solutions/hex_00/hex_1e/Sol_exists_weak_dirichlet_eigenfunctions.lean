-- Prove2me | solution 1 for exists_weak_dirichlet_eigenfunctions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:17.648325+00:00
-- url     : https://prove2.me/submissions/aab38e78-707c-43bf-b37c-9788eb6ee024

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_bc.hex_de.Thm_conformal_weak_eigenfunctions
public import Theorems.hex_74.hex_71.Thm_exists_scaled_ball_subset
public import Theorems.hex_80.hex_f2.Thm_image_mul_ofReal_ball
public import Theorems.hex_56.hex_aa.Thm_image_mul_ofReal_closedBall
public import Theorems.hex_0b.hex_3e.Thm_image_mul_ofReal_sphere


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2)) :
    ∃ u : Fin J.card → ℂ → ℝ, (∀ i, MemLp (u i) 2 (volume.restrict (F '' ball 0 rs))) ∧
      (∀ i, WeakDirichletHelmholtz F rs k (u i)) ∧
      ∀ c : Fin J.card → ℝ,
        (fun z => ∑ i, c i * u i z) =ᵐ[volume.restrict (F '' ball 0 rs)] 0 → c = 0 := by
  obtain ⟨R0, hR0, hsub⟩ := exists_scaled_ball_subset hU hrs.1
    ((closedBall_subset_closedBall hrs.2).trans hDU)
  set G : ℂ → ℂ := fun η => F (rs * η)
  have himg : ∀ A : Set ℂ, G '' A = F '' ((fun η : ℂ => (rs : ℂ) * η) '' A) := fun A =>
    (image_image F _ A).symm
  have hball : G '' ball 0 1 = F '' ball 0 rs := by rw [himg, image_mul_ofReal_ball hrs.1]
  have hcl : G '' closedBall 0 1 = F '' closedBall 0 rs := by
    rw [himg, image_mul_ofReal_closedBall hrs.1]
  have hsph : G '' sphere 0 1 = F '' sphere 0 rs := by
    rw [himg, image_mul_ofReal_sphere hrs.1]
  have hmaps : MapsTo (fun η : ℂ => (rs : ℂ) * η) (ball 0 R0) U := by
    intro η hη
    apply hsub
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrs.1]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hη) hrs.1
  have hG : DifferentiableOn ℂ G (ball 0 R0) :=
    hF.comp ((differentiable_id.const_mul (rs : ℂ)).differentiableOn) hmaps
  have hr0 : (rs : ℂ) ≠ 0 := by exact_mod_cast hrs.1.ne'
  have hGinj : InjOn G (ball 0 R0) := fun a ha b hb hab =>
    mul_left_cancel₀ hr0 (hinj (hmaps ha) (hmaps hb) hab)
  obtain ⟨u, h1, h2, h3⟩ := conformal_weak_eigenfunctions hR0 hG hGinj hk J (by
    rw [hball]; exact hJ)
  refine ⟨u, fun i => by rw [← hball]; exact h1 i, fun i => ?_, fun c hc => h3 c (by
    rw [hball]; exact hc)⟩
  intro W w hWo hWsub hws hw0
  have := h2 i W w hWo (by rw [hcl]; exact hWsub) hws (by rw [hsph]; exact hw0)
  rwa [hball] at this
