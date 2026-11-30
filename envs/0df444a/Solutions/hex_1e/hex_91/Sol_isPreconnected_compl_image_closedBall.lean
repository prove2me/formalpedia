-- Prove2me | solution 1 for isPreconnected_compl_image_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:54:30.599547+00:00
-- url     : https://prove2.me/submissions/3b5add09-20ac-40fd-a4ce-17f667c2c780

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : IsPreconnected (F '' closedBall 0 r)ᶜ := by
  have hball1 : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hrU : closedBall (0 : ℂ) r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hDU
  have hO : IsOpen (F '' ball 0 1) :=
    isOpen_image_of_injOn isOpen_ball (convex_ball _ _).isPreconnected
      (hF.mono hball1) (hinj.mono hball1) subset_rfl isOpen_ball
  have hAc : IsCompact (F '' closedBall 0 r) :=
    (isCompact_closedBall 0 r).image_of_continuousOn (hF.continuousOn.mono hrU)
  have hAo : IsOpen (F '' closedBall 0 r)ᶜ := hAc.isClosed.isOpen_compl
  have hAO : F '' closedBall 0 r ⊆ F '' ball 0 1 := image_mono (closedBall_subset_ball hr.2)
  -- the connected set `W = F(r < |z| < 1)`
  set W := (fun p : ℝ × ℝ => F (p.1 * exp (p.2 * I))) '' (Ioo r 1 ×ˢ univ) with hWdef
  have hpolar : ∀ p ∈ Ioo r 1 ×ˢ (univ : Set ℝ), (p.1 : ℂ) * exp (p.2 * I) ∈ ball (0 : ℂ) 1 ∧
      (p.1 : ℂ) * exp (p.2 * I) ∉ closedBall (0 : ℂ) r := by
    rintro ⟨ρ, θ⟩ ⟨hρ, -⟩
    have hn : ‖(ρ : ℂ) * exp (θ * I)‖ = ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr.1.trans hρ.1)]
    simp only [mem_ball, dist_zero_right, mem_closedBall, not_le]
    rw [hn]; exact ⟨hρ.2, hρ.1⟩
  have hWc : IsPreconnected W := by
    refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ ?_
    intro p hp
    have h1 := (hpolar p hp).1
    have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) p := by fun_prop
    have hFc : ContinuousAt F ((p.1 : ℂ) * exp (p.2 * I)) :=
      (hF.differentiableAt (hU.mem_nhds (hball1 h1))).continuousAt
    exact (ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) hFc
      hc).continuousWithinAt
  have hWA : W ⊆ (F '' closedBall 0 r)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ ⟨z', hz', hFz⟩
    have := hinj (hrU hz') (hball1 (hpolar p hp).1) hFz
    exact (hpolar p hp).2 (this ▸ hz')
  have hW0 : F (((r + 1) / 2 : ℝ) * exp ((0 : ℝ) * I)) ∈ W :=
    ⟨((r + 1) / 2, 0), ⟨⟨by linarith [hr.2], by linarith [hr.2]⟩, mem_univ _⟩, rfl⟩
  -- points of `F(𝔻) \ A` lie in `W`
  have hOW : ∀ y ∈ F '' ball 0 1, y ∉ F '' closedBall 0 r → y ∈ W := by
    rintro _ ⟨z, hz, rfl⟩ hzA
    have hzr : r < ‖z‖ := by
      by_contra h
      exact hzA ⟨z, by simpa using not_lt.1 h, rfl⟩
    refine ⟨(‖z‖, arg z), ⟨⟨hzr, by simpa using hz⟩, mem_univ _⟩, ?_⟩
    simp only
    rw [Complex.norm_mul_exp_arg_mul_I]
  set w0 := F (((r + 1) / 2 : ℝ) * exp ((0 : ℝ) * I))
  have key : (F '' closedBall 0 r)ᶜ ⊆ connectedComponentIn (F '' closedBall 0 r)ᶜ w0 := by
    intro x hx
    set C := connectedComponentIn (F '' closedBall 0 r)ᶜ x with hC
    have hCo : IsOpen C := hAo.connectedComponentIn
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hCA : C ⊆ (F '' closedBall 0 r)ᶜ := connectedComponentIn_subset _ _
    -- `C` is not closed
    have hnc : ¬ IsClosed C := by
      intro hcl
      rcases isClopen_iff.1 ⟨hcl, hCo⟩ with h | h
      · rw [h] at hxC; exact hxC
      · have h0 : F 0 ∈ F '' closedBall 0 r := ⟨0, by simp [hr.1.le], rfl⟩
        exact hCA (h ▸ mem_univ (F 0)) h0
    obtain ⟨p, hpcl, hpC⟩ : ∃ p ∈ closure C, p ∉ C := by
      by_contra h
      push_neg at h
      exact hnc (closure_subset_iff_isClosed.1 h)
    -- the boundary point `p` lies in `A`
    have hpA : p ∈ F '' closedBall 0 r := by
      by_contra hpA
      obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hAo p hpA
      obtain ⟨q, hqB, hqC⟩ := mem_closure_iff.1 hpcl (ball p ε) isOpen_ball (mem_ball_self hε)
      have hsub : ball p ε ⊆ connectedComponentIn (F '' closedBall 0 r)ᶜ q :=
        (convex_ball p ε).isPreconnected.subset_connectedComponentIn hqB hεA
      rw [← connectedComponentIn_eq hqC] at hsub
      exact hpC (hsub (mem_ball_self hε))
    obtain ⟨y, hyO, hyC⟩ := mem_closure_iff.1 hpcl _ hO (hAO hpA)
    have hyW : y ∈ W := hOW y hyO (hCA hyC)
    have hWC : W ⊆ C := by
      have := hWc.subset_connectedComponentIn hyW hWA
      rwa [← connectedComponentIn_eq hyC] at this
    have := connectedComponentIn_eq (hWC hW0)
    rw [← this]
    exact hxC
  have heq : connectedComponentIn (F '' closedBall 0 r)ᶜ w0 = (F '' closedBall 0 r)ᶜ :=
    Subset.antisymm (connectedComponentIn_subset _ _) key
  rw [← heq]
  exact isPreconnected_connectedComponentIn
