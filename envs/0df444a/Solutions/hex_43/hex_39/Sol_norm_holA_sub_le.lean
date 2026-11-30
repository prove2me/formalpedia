-- Prove2me | solution 1 for norm_holA_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:49.664306+00:00
-- url     : https://prove2.me/submissions/63ec6abb-d3dd-4376-9e83-a987678268b7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac
public import Theorems.hex_ca.hex_dd.Thm_continuousOn_holA_integrand
public import Theorems.hex_73.hex_ea.Thm_norm_holW_sub_le
public import Theorems.hex_8c.hex_eb.Thm_norm_conj_projE0_le
public import Theorems.hex_df.hex_6f.Thm_uniform_in_snd
public import Theorems.hex_dc.hex_ce.Thm_continuousOn_dAng_uncurry
public import Theorems.hex_6b.hex_5f.Thm_continuousOn_coefAng_uncurry
public import Theorems.hex_88.hex_47.Thm_continuousOn_jac_uncurry
public import Theorems.hex_32.hex_c9.Thm_coefAng_sub_coefAng
public import Theorems.hex_58.hex_51.Thm_norm_coefAng_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r₀| < η → ∀ k' : ℝ, |k' - k| < η →
      ‖holA G k' s - holA G k r₀‖ ≤ ε := by
  set b := (1 + r₀) / 2 with hbdef
  have hb : b < 1 := by rw [hbdef]; linarith [hr₀.2]
  have hr₀b : r₀ ∈ Icc 0 b := ⟨hr₀.1, by rw [hbdef]; linarith [hr₀.2]⟩
  obtain ⟨MJ, hMJ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (continuous_jac hG hr₀).continuousOn
  have hMJ0 : 0 ≤ |MJ| := abs_nonneg _
  have hpi := Real.pi_pos
  set ε₁ := ε / (16 * π ^ 2 * (|MJ| + 1)) with hε₁
  set ε₂ := ε / (4 * π) with hε₂
  have hε₁pos : 0 < ε₁ := by positivity
  have hε₂pos : 0 < ε₂ := by positivity
  obtain ⟨η₁, hη₁, h₁⟩ := uniform_in_snd ((continuousOn_coefAng_uncurry k hG hb).mono
    (prod_mono_right (subset_univ (Icc 0 (2 * π))))) hr₀b (half_pos hε₁pos)
  obtain ⟨Md, hMd⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn
    ((continuousOn_dAng_uncurry hG hb).mono (prod_mono_right (subset_univ _)))
  set η₃ := ε₁ / (4 * (|Md| + 1)) with hη₃
  have hη₃pos : 0 < η₃ := by positivity
  obtain ⟨η₂, hη₂, h₂⟩ := uniform_in_snd ((continuousOn_jac_uncurry hG hb).mono
    (prod_mono_right (subset_univ (Icc 0 (2 * π))))) hr₀b hε₂pos
  have hbr : 0 < b - r₀ := by rw [hbdef]; linarith [hr₀.2]
  refine ⟨min (min (min η₁ η₂) (b - r₀)) η₃, lt_min (lt_min (lt_min hη₁ hη₂) hbr) hη₃pos,
    fun s hs hsη' k' hk' => ?_⟩
  have hkη : |k' - k| < η₃ := lt_of_lt_of_le hk' (min_le_right _ _)
  have hsη : |s - r₀| < min (min η₁ η₂) (b - r₀) := lt_of_lt_of_le hsη' (min_le_left _ _)
  have hsη₁ : |s - r₀| < η₁ := lt_of_lt_of_le hsη ((min_le_left _ _).trans (min_le_left _ _))
  have hsη₂ : |s - r₀| < η₂ := lt_of_lt_of_le hsη ((min_le_left _ _).trans (min_le_right _ _))
  have hsb : s ∈ Icc 0 b := by
    have := lt_of_lt_of_le hsη (min_le_right _ _)
    rw [abs_lt] at this
    exact ⟨hs.1, by linarith [this.2]⟩
  have hC : ∀ θ ∈ Icc 0 (2 * π), ‖coefAng G k' s θ - coefAng G k r₀ θ‖ ≤ ε₁ := fun θ hθ => by
    have h1 := h₁ s hsb hsη₁ θ hθ
    rw [dist_eq_norm] at h1
    have h2 : ‖coefAng G k' s θ - coefAng G k s θ‖ ≤ ε₁ / 2 := by
      rw [coefAng_sub_coefAng]
      refine (norm_coefAng_le _ _ _ _).trans ?_
      have hd : ‖dAng G s θ‖ ≤ |Md| := (hMd (s, θ) ⟨hsb, hθ⟩).trans (le_abs_self _)
      calc 2 * |k' - k| * ‖dAng G s θ‖ ≤ 2 * η₃ * |Md| := by gcongr
        _ ≤ ε₁ / 2 := by
          rw [hη₃]
          have : 2 * (ε₁ / (4 * (|Md| + 1))) * |Md| = ε₁ / 2 * (|Md| / (|Md| + 1)) := by
            field_simp; ring
          rw [this]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [div_le_one (by positivity)]; linarith
    calc ‖coefAng G k' s θ - coefAng G k r₀ θ‖
        = ‖(coefAng G k' s θ - coefAng G k s θ) + (coefAng G k s θ - coefAng G k r₀ θ)‖ := by
          congr 1; abel
      _ ≤ ε₁ / 2 + ε₁ / 2 := (norm_add_le _ _).trans (add_le_add h2 h1.le)
      _ = ε₁ := by ring
  have hJ : ∀ θ ∈ Icc 0 (2 * π), |jac G s θ - jac G r₀ θ| ≤ ε₂ := fun θ hθ => by
    have := h₂ s hsb hsη₂ θ hθ
    rw [Real.dist_eq] at this
    exact this.le
  have hW : ∀ θ ∈ Icc 0 (2 * π), ‖holW G k' s θ - holW G k r₀ θ‖ ≤ ε₁ * (2 * π) := fun θ hθ =>
    (norm_holW_sub_le hG hr₀ hs hC hθ).trans (by gcongr; exact hθ.2)
  have hpt : ∀ θ ∈ Icc 0 (2 * π),
      ‖((jac G s θ : ℝ) : ℂ) • (star (holW G k' s θ) * projE0 * holW G k' s θ) -
        ((jac G r₀ θ : ℝ) : ℂ) • (star (holW G k r₀ θ) * projE0 * holW G k r₀ θ)‖ ≤
        ε₂ + |MJ| * (2 * (ε₁ * (2 * π))) := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := norm_conj_projE0_le
      (holW_mem_unitary k' isOpen_ball hG (circ_mem_ball hs) hθ)
      (holW_mem_unitary k isOpen_ball hG (circ_mem_ball hr₀) hθ)
    set As := star (holW G k' s θ) * projE0 * holW G k' s θ
    set Ar := star (holW G k r₀ θ) * projE0 * holW G k r₀ θ
    have heq : ((jac G s θ : ℝ) : ℂ) • As - ((jac G r₀ θ : ℝ) : ℂ) • Ar =
        ((jac G s θ - jac G r₀ θ : ℝ) : ℂ) • As + ((jac G r₀ θ : ℝ) : ℂ) • (As - Ar) := by
      simp only [ofReal_sub, sub_smul, smul_sub]
      module
    rw [heq]
    calc ‖((jac G s θ - jac G r₀ θ : ℝ) : ℂ) • As + ((jac G r₀ θ : ℝ) : ℂ) • (As - Ar)‖
        ≤ ‖((jac G s θ - jac G r₀ θ : ℝ) : ℂ) • As‖ + ‖((jac G r₀ θ : ℝ) : ℂ) • (As - Ar)‖ :=
          norm_add_le _ _
      _ = |jac G s θ - jac G r₀ θ| * ‖As‖ + |jac G r₀ θ| * ‖As - Ar‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ ε₂ * 1 + |MJ| * (2 * (ε₁ * (2 * π))) := by
          have hJr : |jac G r₀ θ| ≤ |MJ| := by
            have := hMJ θ hθ
            rw [Real.norm_eq_abs] at this
            exact this.trans (le_abs_self _)
          have hAsAr : ‖As - Ar‖ ≤ 2 * (ε₁ * (2 * π)) :=
            h2.trans (mul_le_mul_of_nonneg_left (hW θ hθ) zero_le_two)
          exact add_le_add (mul_le_mul (hJ θ hθ) h1 (norm_nonneg _) hε₂pos.le)
            (mul_le_mul hJr hAsAr (norm_nonneg _) hMJ0)
      _ = ε₂ + |MJ| * (2 * (ε₁ * (2 * π))) := by ring
  have hint : ∀ k'' : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun θ => ((jac G t θ : ℝ) : ℂ) •
      (star (holW G k'' t θ) * projE0 * holW G k'' t θ)) volume 0 (2 * π) := fun k'' t ht =>
    (continuousOn_holA_integrand k'' hG ht).intervalIntegrable_of_Icc (by positivity)
  rw [holA, holA, ← intervalIntegral.integral_sub (hint k' s hs) (hint k r₀ hr₀)]
  calc _ ≤ (ε₂ + |MJ| * (2 * (ε₁ * (2 * π)))) * |2 * π - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => hpt θ ?_
        rw [uIoc_of_le (by positivity)] at hθ
        exact Ioc_subset_Icc_self hθ
    _ = 2 * π * ε₂ + 8 * π ^ 2 * |MJ| * ε₁ := by
        rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; ring
    _ ≤ ε := by
        have e1 : 2 * π * ε₂ = ε / 2 := by rw [hε₂]; field_simp; ring
        have e2 : 8 * π ^ 2 * |MJ| * ε₁ ≤ ε / 2 := by
          have : 8 * π ^ 2 * |MJ| * ε₁ = ε / 2 * (|MJ| / (|MJ| + 1)) := by
            rw [hε₁]; field_simp; ring
          rw [this]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [div_le_one (by positivity)]; linarith
        linarith
