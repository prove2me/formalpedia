-- Prove2me | solution 1 for holVec_unif
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:30.542254+00:00
-- url     : https://prove2.me/submissions/7fef4a6d-fef2-4b40-94c3-3929e186e1eb

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_4f.hex_0f.Thm_norm_unitary_apply
public import Theorems.hex_bc.hex_71.Thm_norm_e0
public import Theorems.hex_d1.hex_00.Thm_continuousOn_holM
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_6b.hex_5f.Thm_continuousOn_coefAng_uncurry
public import Theorems.hex_5e.hex_a0.Thm_holM_mem_unitary
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary
public import Theorems.hex_73.hex_ea.Thm_norm_holW_sub_le
public import Theorems.hex_df.hex_6f.Thm_uniform_in_snd


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r| < η → ∀ θ ∈ Icc 0 (2 * π),
      ‖holVec G k s θ - holVec G k r θ‖ ≤ ε := by
  have hpi := Real.pi_pos
  -- continuity of `M`
  have hM := continuousOn_holM k hG r hr
  rw [Metric.continuousWithinAt_iff] at hM
  obtain ⟨η₁, hη₁, h₁⟩ := hM (ε / 2) (half_pos hε)
  -- uniform continuity of the angular coefficients
  set b := (1 + r) / 2 with hbdef
  have hb : b < 1 := by rw [hbdef]; linarith [hr.2]
  have hrb : r ∈ Icc 0 b := ⟨hr.1, by rw [hbdef]; linarith [hr.2]⟩
  have hbr : 0 < b - r := by rw [hbdef]; linarith [hr.2]
  obtain ⟨η₂, hη₂, h₂⟩ := uniform_in_snd ((continuousOn_coefAng_uncurry k hG hb).mono
    (prod_mono_right (subset_univ (Icc 0 (2 * π))))) hrb
    (by positivity : 0 < ε / (4 * π + 1))
  refine ⟨min (min η₁ η₂) (b - r), lt_min (lt_min hη₁ hη₂) hbr, fun s hs hsr θ hθ => ?_⟩
  have hs1 : |s - r| < η₁ := lt_of_lt_of_le hsr ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : |s - r| < η₂ := lt_of_lt_of_le hsr ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : |s - r| < b - r := lt_of_lt_of_le hsr (min_le_right _ _)
  have hsb : s ∈ Icc 0 b := ⟨hs.1, by rw [abs_lt] at hs3; linarith [hs3.2]⟩
  have hMs : ‖holH G k s * star (holR G k s) - holH G k r * star (holR G k r)‖ < ε / 2 := by
    have := h₁ hs (by rw [Real.dist_eq]; exact hs1)
    rwa [dist_eq_norm] at this
  have hW : ‖holW G k s θ - holW G k r θ‖ ≤ ε / 2 := by
    refine (norm_holW_sub_le hG hr hs (ε := ε / (4 * π + 1)) (fun t ht => ?_) hθ).trans ?_
    · have := h₂ s hsb hs2 t ht
      rw [dist_eq_norm] at this
      exact this.le
    · calc ε / (4 * π + 1) * θ ≤ ε / (4 * π + 1) * (2 * π) := by gcongr; exact hθ.2
        _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  have hWs := holW_mem_unitary k isOpen_ball hG (circ_mem_ball hs) hθ
  have hMr := holM_mem_unitary k hG hr
  have heq : holVec G k s θ - holVec G k r θ =
      (holH G k s * star (holR G k s) - holH G k r * star (holR G k r)) (star (holW G k s θ) e0) +
      (holH G k r * star (holR G k r)) ((star (holW G k s θ) - star (holW G k r θ)) e0) := by
    simp only [holVec, ContinuousLinearMap.sub_apply, map_sub]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_unitary_apply hMr]
  have e1 : ‖(holH G k s * star (holR G k s) - holH G k r * star (holR G k r))
      (star (holW G k s θ) e0)‖ ≤ ε / 2 := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_unitary_apply (Unitary.star_mem hWs), norm_e0, mul_one]
    exact hMs.le
  have e2 : ‖(star (holW G k s θ) - star (holW G k r θ)) e0‖ ≤ ε / 2 := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(star_sub (holW G k s θ) (holW G k r θ)).symm, norm_star, norm_e0, mul_one]
    exact hW
  linarith
