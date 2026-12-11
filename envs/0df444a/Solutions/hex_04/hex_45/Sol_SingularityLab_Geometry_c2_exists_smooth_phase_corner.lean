-- Prove2me | solution 1 for SingularityLab.Geometry.c2_exists_smooth_phase_corner
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:23:12.386844+00:00
-- url     : https://prove2.me/submissions/c4358b72-69ad-4ea5-b064-3a4b10602f9d

import Mathlib
import Theorems.hex_40.hex_2a.Thm_SingularityLab_Geometry_c2_exists_slow_smooth_cutoff

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Genuine C-infinity corner smoothing. Both actual exterior curves are kept
on their exterior half-lines, hence on open germs around the cutting parameters.
The transition preserves the actual strict open phase condition throughout.
The parameter speed is not set to zero at any junction. -/
private theorem __p2m_sourceProof_7dc954ac27412a20 {F₀ F₁ : ℝ → E}
    (hF₀ : ContDiff ℝ (⊤ : ℕ∞) F₀) (hF₁ : ContDiff ℝ (⊤ : ℕ∞) F₁)
    (hjoin : F₀ 0 = F₁ 0) {P : Set (E × E)} (hP : IsOpen P)
    (hsegment : ∀ s ∈ Icc (0 : ℝ) 1,
      (F₀ 0, (1-s) • deriv F₀ 0 + s • deriv F₁ 0) ∈ P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (ξ : ℝ → E), 0 < r ∧ r < ρ ∧ ContDiff ℝ (⊤ : ℕ∞) ξ ∧
      EqOn ξ F₀ (Iic (-r/2)) ∧ EqOn ξ F₁ (Ici (r/2)) ∧
      ∀ t ∈ Icc (-r) r, (ξ t, deriv ξ t) ∈ P := by
  let x : E := F₀ 0
  let v₀ : E := deriv F₀ 0
  let v₁ : E := deriv F₁ 0
  let V : ℝ → E := fun s => (1-s) • v₀ + s • v₁
  let K : Set (E × E) := (fun s => (x, V s)) '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKP : K ⊆ P := by
    rintro _ ⟨s, hs, rfl⟩
    exact hsegment s hs
  obtain ⟨Δ, hΔ, hΔP⟩ := hK.exists_thickening_subset_open hP hKP
  let η : ℝ := min (Δ/4) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηΔ : η ≤ Δ/4 := min_le_left _ _
  have hηone : η ≤ 1/2 := min_le_right _ _
  have hd₀ : Continuous (deriv F₀) := hF₀.continuous_deriv (by simp)
  have hd₁ : Continuous (deriv F₁) := hF₁.continuous_deriv (by simp)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖F₀ t - x‖ < η ∧ ‖F₁ t - x‖ < η ∧
      ‖deriv F₀ t - v₀‖ < η ∧ ‖deriv F₁ t - v₁‖ < η := by
    have hx₀ : F₀ 0 = x := rfl
    have hx₁ : F₁ 0 = x := hjoin.symm
    have hp₀ := hF₀.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds x hη)
    have hp₁ := hF₁.continuous.continuousAt.preimage_mem_nhds
      (by rw [hx₁]; exact Metric.ball_mem_nhds x hη)
    have hv₀ := hd₀.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds v₀ hη)
    have hv₁ := hd₁.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds v₁ hη)
    filter_upwards [hp₀, hp₁, hv₀, hv₁] with t ht₀ ht₁ htv₀ htv₁
    exact ⟨by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using ht₀,
      by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using ht₁,
      by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using htv₀,
      by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using htv₁⟩
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let r : ℝ := min d ρ / 2
  have hr : 0 < r := half_pos (lt_min hd hρ)
  have hrd : r < d := by
    dsimp only [r]
    linarith [min_le_left d ρ, lt_min hd hρ]
  have hrρ : r < ρ := by
    dsimp only [r]
    linarith [min_le_right d ρ, lt_min hd hρ]
  have hsmall : ∀ t ∈ Icc (-r) r,
      ‖F₀ t - x‖ < η ∧ ‖F₁ t - x‖ < η ∧
      ‖deriv F₀ t - v₀‖ < η ∧ ‖deriv F₁ t - v₁‖ < η := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  let B : ℝ := ‖v₀‖ + ‖v₁‖ + 2
  have hB : 0 < B := by dsimp only [B]; positivity
  let D : ℝ → E := fun t => F₁ t - F₀ t
  have hD : ContDiff ℝ (⊤ : ℕ∞) D := hF₁.sub hF₀
  have hDd : ∀ t : ℝ, deriv D t = deriv F₁ t - deriv F₀ t := by
    intro t
    exact ((hF₁.differentiable (by simp)).differentiableAt.hasDerivAt.sub
      (hF₀.differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have hD0 : D 0 = 0 := sub_eq_zero.mpr hjoin.symm
  have hDB : ∀ t ∈ Icc (-r) r, ‖deriv D t‖ ≤ B := by
    intro t ht
    obtain ⟨hp₀, hp₁, hv₀, hv₁⟩ := hsmall t ht
    have hb₀ : ‖deriv F₀ t‖ ≤ η + ‖v₀‖ := by
      calc
        _ = ‖(deriv F₀ t - v₀) + v₀‖ := by simp
        _ ≤ ‖deriv F₀ t - v₀‖ + ‖v₀‖ := norm_add_le _ _
        _ ≤ η + ‖v₀‖ := by linarith
    have hb₁ : ‖deriv F₁ t‖ ≤ η + ‖v₁‖ := by
      calc
        _ = ‖(deriv F₁ t - v₁) + v₁‖ := by simp
        _ ≤ ‖deriv F₁ t - v₁‖ + ‖v₁‖ := norm_add_le _ _
        _ ≤ η + ‖v₁‖ := by linarith
    rw [hDd]
    exact (norm_sub_le _ _).trans (by dsimp only [B]; linarith)
  have hDlin : ∀ t ∈ Icc (-r) r, ‖D t‖ ≤ B * |t| := by
    intro t ht
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (hD.differentiable (by simp)).differentiableAt) hDB
      (convex_Icc (-r) r) (show (0 : ℝ) ∈ Icc (-r) r by constructor <;> linarith) ht
    simpa only [hD0, sub_zero, Real.norm_eq_abs] using hh
  obtain ⟨χ, hχ, hχrange, hχL, hχR, hχslow⟩ :=
    c2_exists_slow_smooth_cutoff (half_pos hr) (div_pos hΔ (by positivity : 0 < 4 * B))
  let ξ : ℝ → E := fun t => F₀ t + χ t • D t
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := hF₀.add (hχ.smul hD)
  have hξd : ∀ t : ℝ, deriv ξ t = deriv F₀ t + deriv χ t • D t +
      χ t • (deriv F₁ t - deriv F₀ t) := by
    intro t
    have hh : deriv ξ t = deriv F₀ t +
        (χ t • deriv D t + deriv χ t • D t) :=
      ((hF₀.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt.add
        (((hχ.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt.smul
          ((hD.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt) |>.deriv
    rw [hDd] at hh
    rw [hh]
    abel
  refine ⟨r, ξ, hr, hrρ, hξ, ?_, ?_, ?_⟩
  · intro t ht
    change t ≤ -r/2 at ht
    dsimp only [ξ]
    rw [hχL t (by linarith [ht]), zero_smul, add_zero]
  · intro t ht
    dsimp only [ξ, D]
    rw [hχR t ht, one_smul]
    abel
  · intro t ht
    let s : ℝ := χ t
    have hs : s ∈ Icc (0 : ℝ) 1 := hχrange t
    obtain ⟨hp₀, hp₁, hv₀, hv₁⟩ := hsmall t ht
    have hpos : ‖ξ t - x‖ ≤ η := by
      have heq : ξ t - x = (1-s) • (F₀ t-x) + s • (F₁ t-x) := by
        dsimp only [ξ, D, s]
        module
      rw [heq]
      calc
        _ ≤ ‖(1-s) • (F₀ t-x)‖ + ‖s • (F₁ t-x)‖ := norm_add_le _ _
        _ = (1-s) * ‖F₀ t-x‖ + s * ‖F₁ t-x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ ≤ (1-s)*η + s*η := add_le_add
          (mul_le_mul_of_nonneg_left hp₀.le (by linarith [hs.2]))
          (mul_le_mul_of_nonneg_left hp₁.le hs.1)
        _ = η := by ring
    have hcorr : ‖deriv χ t • D t‖ < Δ/4 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hh := hχslow t
      have hmul : |deriv χ t| * ‖D t‖ ≤ B * |t * deriv χ t| := by
        calc
          _ ≤ |deriv χ t| * (B * |t|) := mul_le_mul_of_nonneg_left (hDlin t ht) (abs_nonneg _)
          _ = _ := by rw [abs_mul]; ring
      calc
        _ ≤ B * |t * deriv χ t| := hmul
        _ < B * (Δ/(4*B)) := mul_lt_mul_of_pos_left hh hB
        _ = Δ/4 := by field_simp
    have hvel : ‖deriv ξ t - V s‖ < Δ := by
      have heq : deriv ξ t - V s =
          ((1-s) • (deriv F₀ t-v₀) + s • (deriv F₁ t-v₁)) + deriv χ t • D t := by
        rw [hξd]
        dsimp only [V, s]
        module
      have hbase : ‖(1-s) • (deriv F₀ t-v₀) + s • (deriv F₁ t-v₁)‖ ≤ η := by
        calc
          _ ≤ ‖(1-s) • (deriv F₀ t-v₀)‖ + ‖s • (deriv F₁ t-v₁)‖ := norm_add_le _ _
          _ = (1-s) * ‖deriv F₀ t-v₀‖ + s * ‖deriv F₁ t-v₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
          _ ≤ (1-s)*η + s*η := add_le_add
            (mul_le_mul_of_nonneg_left hv₀.le (by linarith [hs.2]))
            (mul_le_mul_of_nonneg_left hv₁.le hs.1)
          _ = η := by ring
      rw [heq]
      exact (norm_add_le _ _).trans_lt (by linarith)
    apply hΔP
    rw [Metric.mem_thickening_iff]
    refine ⟨(x,V s), ⟨s,hs,rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hpos.trans_lt (by linarith), hvel⟩

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_7dc954ac27412a20) := @SingularityLab.Geometry.__p2m_sourceProof_7dc954ac27412a20
