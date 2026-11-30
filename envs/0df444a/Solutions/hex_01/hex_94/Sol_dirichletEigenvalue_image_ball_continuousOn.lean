-- Prove2me | solution 1 for dirichletEigenvalue_image_ball_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:11.438147+00:00
-- url     : https://prove2.me/submissions/0515d41b-6448-4203-9ca7-3c87c6243ad7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2c.hex_90.Thm_dirichletEigenvalue_anti
public import Theorems.hex_d2.hex_c9.Thm_dirichletEigenvalue_iUnion_directed
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn
public import Theorems.hex_25.hex_87.Thm_dirichletEigenvalue_image_ball_le_of_dilation
public import Theorems.hex_88.hex_74.Thm_eventually_dilation_bound

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hinj : InjOn F U) (j : ℕ) :
    ContinuousOn (fun r : ℝ => dirichletEigenvalue (F '' ball 0 r) j) (Ioc 0 1) := by
  set f : ℝ → ENNReal := fun r => dirichletEigenvalue (F '' ball 0 r) j with hfdef
  have hanti : ∀ {a b : ℝ}, a ≤ b → f b ≤ f a := fun h =>
    dirichletEigenvalue_anti (image_mono (ball_subset_ball h)) j
  have hball1 : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hopen : ∀ s : ℝ, s ≤ 1 → IsOpen (F '' ball 0 s) := fun s hs =>
    isOpen_image_of_injOn isOpen_ball (convex_ball _ _).isPreconnected
      (hF.mono hball1) (hinj.mono hball1) (ball_subset_ball hs) isOpen_ball
  intro r hr
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal t * a) (𝓝[>] 1)
        (𝓝 (ENNReal.ofReal 1 * a)) :=
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal tendsto_id) (Or.inl (by simp))).mono_left
        nhdsWithin_le_nhds
    rw [ENNReal.ofReal_one, one_mul] at hlim
    obtain ⟨t, hta, ht1⟩ := ((hlim.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, hbd⟩ := eventually_dilation_bound F U hU hDU hF hinj hr.1 (t := t) ht1
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : r < r + δ))] with s hs hsδ
    rcases le_or_gt s r with hsr | hsr
    · exact ha.trans_le (hanti hsr)
    · by_contra hle
      push_neg at hle
      have hcmp := dirichletEigenvalue_image_ball_le_of_dilation F U hU hDU hF hinj hr.1
        hsr.le hs.2 (by linarith : (0 : ℝ) < t) (hbd s hsr.le hsδ hs.2) j
      have : f r ≤ ENNReal.ofReal t * a := hcmp.trans (by gcongr)
      exact absurd (this.trans_lt hta) (lt_irrefl _)
  · intro a ha
    have : Nonempty (Ioo 0 r) := ⟨⟨r / 2, by linarith [hr.1], by linarith [hr.1]⟩⟩
    have hU' : F '' ball 0 r = ⋃ s : Ioo 0 r, F '' ball 0 (s : ℝ) := by
      rw [← image_iUnion]
      congr 1
      ext z
      simp only [mem_ball_iff_norm, sub_zero, mem_iUnion]
      constructor
      · intro hz
        refine ⟨⟨(‖z‖ + r) / 2, by linarith [norm_nonneg z], by linarith⟩, ?_⟩
        show ‖z‖ < (‖z‖ + r) / 2
        linarith
      · rintro ⟨s, hs⟩; exact hs.trans s.2.2
    have hinf := dirichletEigenvalue_iUnion_directed (fun s : Ioo 0 r => F '' ball 0 (s : ℝ))
      (fun s => hopen s (s.2.2.le.trans hr.2))
      (fun s₁ s₂ => ⟨if (s₁ : ℝ) ≤ s₂ then s₂ else s₁, by
        split_ifs with h
        · exact ⟨image_mono (ball_subset_ball h), subset_rfl⟩
        · exact ⟨subset_rfl, image_mono (ball_subset_ball (by push_neg at h; exact h.le))⟩⟩) j
    rw [← hU'] at hinf
    have hlt : ⨅ s : Ioo 0 r, dirichletEigenvalue (F '' ball 0 (s : ℝ)) j < a := hinf ▸ ha
    obtain ⟨s₀, hs₀⟩ := iInf_lt_iff.1 hlt
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds s₀.2.2)] with s hs
    exact (hanti (le_of_lt hs)).trans_lt hs₀
