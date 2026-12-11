-- Prove2me | solution 1 for FiniteEnergyPlane.exists_lintegral_norm_fderiv_sq_lt_top_local_boundary_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T15:19:35.37716+00:00
-- url     : https://prove2.me/submissions/bea53a35-3a00-4a10-846d-56f6070f0b9a

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_07.hex_46.Thm_FiniteEnergyPlane_norm_le_add_of_norm_sub_one_mul_fderiv_le
import Theorems.hex_be.hex_cd.Thm_FiniteEnergyPlane_lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top
import Theorems.hex_36.hex_0f.Thm_FiniteEnergyPlane_isCompact_aCoord_slab
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Radial retraction toward `1` onto `closedBall 1 c`. -/
noncomputable def gbb2Retract (c : ℝ) (z : ℂ) : ℂ := 1 + (min 1 (c / ‖z - 1‖) : ℝ) • (z - 1)

theorem gbb2Retract_coef_mem (c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    min 1 (c / ‖z - 1‖) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg hc (norm_nonneg _)), min_le_left _ _⟩

theorem gbb2Retract_eq (c : ℝ) {z : ℂ} (hz : ‖z - 1‖ < c) : gbb2Retract c z = z := by
  unfold gbb2Retract
  rcases eq_or_ne z 1 with h | h
  · subst h; simp
  · have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have h1 : 1 ≤ c / ‖z - 1‖ := by rw [le_div_iff₀ hp]; linarith
    rw [min_eq_left h1, one_smul]; ring

theorem gbb2Retract_norm_le (c : ℝ) (hc : 0 ≤ c) (z : ℂ) : ‖gbb2Retract c z - 1‖ ≤ c := by
  unfold gbb2Retract
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (gbb2Retract_coef_mem c hc z).1]
  rcases eq_or_ne ‖z - 1‖ 0 with h | h
  · rw [h, mul_zero]; exact hc
  · calc min 1 (c / ‖z - 1‖) * ‖z - 1‖ ≤ c / ‖z - 1‖ * ‖z - 1‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = c := div_mul_cancel₀ c h

theorem gbb2Retract_mem (c : ℝ) (hc : 0 ≤ c) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    gbb2Retract c z ∈ closedBall (0 : ℂ) 1 :=
  (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem (by simp) hz (gbb2Retract_coef_mem c hc z)

theorem gbb2Retract_ne (c : ℝ) (hc : 0 < c) {z : ℂ} (hz : z ≠ 1) : gbb2Retract c z ≠ 1 := by
  unfold gbb2Retract
  intro h
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hm : 0 < min 1 (c / ‖z - 1‖) := lt_min one_pos (div_pos hc hp)
  have h0 : (min 1 (c / ‖z - 1‖) : ℝ) • (z - 1) = 0 := by
    have : (1 : ℂ) + (min 1 (c / ‖z - 1‖) : ℝ) • (z - 1) - 1 = 0 := by rw [h]; ring
    simpa using this
  rcases smul_eq_zero.1 h0 with h1 | h1
  · linarith
  · exact hz (sub_eq_zero.1 h1)

theorem gbb2Retract_continuousOn (c : ℝ) :
    ContinuousOn (gbb2Retract c) {z : ℂ | z ≠ 1} := by
  unfold gbb2Retract
  have h1 : ContinuousOn (fun z : ℂ => (min 1 (c / ‖z - 1‖) : ℝ)) {z : ℂ | z ≠ 1} :=
    (continuous_const.min continuous_id : Continuous fun x : ℝ => min 1 x).comp_continuousOn
      (continuousOn_const.div
        ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
        fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  have h2 : ContinuousOn (fun z : ℂ => z - 1) {z : ℂ | z ≠ 1} :=
    (continuous_id.sub continuous_const).continuousOn
  exact continuousOn_const.add (h1.smul h2)

/-- Finite Dirichlet energy near a boundary puncture, local form. -/
theorem exists_lintegral_norm_fderiv_sq_lt_top_local_boundary_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∫⁻ z in ball 0 1 ∩ ball 1 s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ := by
  obtain ⟨rG, hrG, C, hC⟩ := hG
  set r₂ : ℝ := min r rG / 2 with hr₂
  have hr₂pos : 0 < r₂ := by positivity
  have hr₂r : r₂ < r := by have := min_le_left r rG; linarith
  have hr₂G : r₂ < rG := by have := min_le_right r rG; linarith
  set η := max C 0 with hη
  set f : ℂ → ℝ := fun z => aCoord H (u z) with hf
  set Dl : Set ℂ := (closedBall 0 1 ∩ ball 1 r) \ {1} with hDl
  have hSK : ∀ y ∈ e '' K, y ≠ 0 := by
    rintro _ ⟨k, hk, rfl⟩ h0
    have h1 : H (e k) = 1 := he.2.2.1 (hKρ hk)
    have := hH.2.2 (e k) h1
    rw [h0] at this; simp at this
  have hcompK : IsCompact (e '' K) := hK.image he.1.continuous
  have hacont : ContinuousOn (aCoord H) (e '' K) := fun y hy =>
    ((contDiffAt_aCoord_proj H hH y (hSK y hy)).1.continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := hcompK.exists_bound_of_continuousOn hacont
  have hBo : IsOpen (ball (0 : ℂ) 1 ∩ ball 1 r) := isOpen_ball.inter isOpen_ball
  have hmem : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 r, z ∈ Dl := by
    intro z hz
    refine ⟨⟨ball_subset_closedBall hz.1, hz.2⟩, ?_⟩
    rintro rfl
    simpa using hz.1
  have hcf : ContinuousOn f Dl := fun z hz =>
    ((contDiffAt_aCoord_proj H hH (u z) (hu₀ z hz)).1.continuousAt).comp_continuousWithinAt
      (hu.continuousOn z hz)
  -- the retracted function, continuous on the whole punctured disk
  set π₂ : ℂ → ℂ := gbb2Retract r₂ with hπ₂
  set f' : ℂ → ℝ := fun z => f (π₂ z) with hf'
  have hπD : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, π₂ z ∈ Dl := by
    intro z hz
    refine ⟨⟨gbb2Retract_mem r₂ hr₂pos.le hz.1, ?_⟩, gbb2Retract_ne r₂ hr₂pos hz.2⟩
    rw [mem_ball, dist_eq_norm]
    exact (gbb2Retract_norm_le r₂ hr₂pos.le z).trans_lt hr₂r
  have hcf' : ContinuousOn f' (closedBall 0 1 \ {1}) :=
    hcf.comp ((gbb2Retract_continuousOn r₂).mono fun z hz => hz.2) hπD
  have hloc : ∀ z : ℂ, ‖z - 1‖ < r₂ → f' =ᶠ[𝓝 z] f := by
    intro z hz
    have ho : IsOpen {y : ℂ | ‖y - 1‖ < r₂} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [ho.mem_nhds hz] with y hy
    simp only [hf', hπ₂, gbb2Retract_eq r₂ hy]
  have hdf : ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r₂ →
      DifferentiableAt ℝ f' z ∧ ‖z - 1‖ * ‖fderiv ℝ f' z‖ ≤ η := by
    intro z hz hzr
    have hzB : z ∈ ball (0 : ℂ) 1 ∩ ball 1 r :=
      ⟨hz, by rw [mem_ball, dist_eq_norm]; linarith⟩
    have hdiff : DifferentiableAt ℝ f z :=
      ((contDiffAt_aCoord_proj H hH (u z) (hu₀ z (hmem z hzB))).1.differentiableAt
        (by simp)).comp z (hhol z hzB).1
    refine ⟨hdiff.congr_of_eventuallyEq (hloc z hzr), ?_⟩
    rw [(hloc z hzr).fderiv_eq]
    calc ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ ‖z - 1‖ * gradNorm H u z :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
      _ ≤ C := hC z hz (by linarith)
      _ ≤ η := le_max_left _ _
  have hBf : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ‖z - 1‖ < r₂ → ‖f' z‖ ≤ B := by
    intro z hz hz1 hzr
    have : f' z = f z := by simp only [hf', hπ₂, gbb2Retract_eq r₂ hzr]
    rw [this]
    exact hB _ (hb z ⟨hz, by rw [mem_ball, dist_eq_norm]; linarith⟩ hz1)
  have hbound := norm_le_add_of_norm_sub_one_mul_fderiv_le f' r₂ η B hr₂pos (le_max_right _ _)
    hcf' hdf hBf
  refine ⟨r₂, hr₂pos, ?_⟩
  have hsub : ball (0 : ℂ) 1 ∩ ball 1 r₂ ⊆ ball 0 1 ∩ ball 1 r := fun z hz =>
    ⟨hz.1, ball_subset_ball hr₂r.le hz.2⟩
  have hmaps : Set.MapsTo u (ball (0 : ℂ) 1 ∩ ball 1 r₂)
      {y | y ≠ 0 ∧ |aCoord H y| ≤ B + π * η} := by
    rintro z ⟨hz, hzr⟩
    refine ⟨hu₀ z (hmem z (hsub ⟨hz, hzr⟩)), ?_⟩
    have hzr' : ‖z - 1‖ < r₂ := by rwa [mem_ball, dist_eq_norm] at hzr
    have h := hbound z hz hzr'
    have : f' z = f z := by simp only [hf', hπ₂, gbb2Retract_eq r₂ hzr']
    rw [this, Real.norm_eq_abs] at h
    exact h
  have hEU : energy H (ball (0 : ℂ) 1 ∩ ball 1 r₂) u < ⊤ := by
    refine lt_of_le_of_lt ?_ hE
    unfold energy
    exact iSup₂_mono fun φ _ => lintegral_mono_set hsub
  exact lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top H hH J hJ _
    (isOpen_ball.inter isOpen_ball) _ (isCompact_aCoord_slab H hH J hJ (B + π * η))
    (fun h => h.1 rfl) u hmaps (fun z hz => hhol z (hsub hz)) hEU

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∫⁻ z in ball 0 1 ∩ ball 1 s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ :=
  exists_lintegral_norm_fderiv_sq_lt_top_local_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ r hr u hu hu₀ hhol hE hb hG
