-- Prove2me | solution 1 for FiniteEnergyPlane.isFastPlane_and_isEmbeddedPlane_of_rescaled_limit
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T12:47:47.410988+00:00
-- url     : https://prove2.me/submissions/5a2953dd-203e-48fd-b15a-28cf2e0d71db

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_11.hex_26.Thm_FiniteEnergyPlane_hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero
import Theorems.hex_79.hex_34.Thm_FiniteEnergyPlane_piDs_shiftA_comp_affine
import Theorems.hex_34.hex_4e.Thm_FiniteEnergyPlane_isEmbeddedPlane_of_tendstoCInftyLocOn_of_injOn
import Theorems.hex_53.hex_b8.Thm_FiniteEnergyPlane_T_eq_of_isNondegenerateEnd
import Theorems.hex_32.hex_6b.Thm_FiniteEnergyPlane_exists_not_isCZAtLeast_three_of_windInf_le_one
import Theorems.hex_c5.hex_05.Thm_FiniteEnergyPlane_isFastPlane_iff_hasWindInfAt_one
import Theorems.hex_1c.hex_58.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem fwm_fe_mono {n : ℕ} (H : V n → ℝ) (J : V n → V n →L[ℝ] V n)
    {U U' : Set ℂ} (hsub : U' ⊆ U) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) :
    IsFiniteEnergyCurve H J U' u := by
  refine ⟨hu.1.mono hsub, fun z hz => hu.2.1 z (hsub hz), fun z hz => hu.2.2.1 z (hsub hz), ?_⟩
  refine lt_of_le_of_lt ?_ hu.2.2.2
  exact iSup₂_mono fun φ _ => lintegral_mono_set hsub

theorem isFastPlane_and_isEmbeddedPlane_of_rescaled_limit_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0})
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hz : Tendsto z atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, 0 < δ n)
    (hv : JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
      (Γ : Set ℂ)ᶜ)
    (hvf : IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v) (hvP : IsNondegenerateEnd H v cylInf P 1)
    (hvE : 0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v)
    (hΓ : ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1)) :
    IsFastPlane H J v ∧ IsEmbeddedPlane v := by
  classical
  obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  -- the disks are finite-energy curves on the open disk
  have hfin : ∀ n, IsFiniteEnergyCurve H J (ball 0 1) (u n) := fun n => by
    obtain ⟨⟨-, h₂, h₃, h₄, h₅, -⟩, -⟩ := hu n
    simp only [Finset.coe_empty, Set.diff_empty] at h₂ h₃ h₄ h₅
    exact ⟨h₂.mono ball_subset_closedBall, fun z hz => h₃ z (ball_subset_closedBall hz), h₄, h₅⟩
  -- the rescaled maps and the radii of their domains
  set f : ℕ → ℂ → V 1 := fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w) with hfdef
  set r : ℕ → ℝ := fun n => (1 - ‖z n‖) / δ n with hrdef
  have hr : Tendsto r atTop atTop := by
    have h1 : Tendsto (fun n => 1 - ‖z n‖) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz.norm
    have h2 : Tendsto (fun n => (δ n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hδ, Eventually.of_forall hδ₀⟩)
    simpa [hrdef, div_eq_mul_inv] using h1.pos_mul_atTop one_pos h2
  have hball : ∀ n, ∀ w ∈ ball (0 : ℂ) (r n), z n + (δ n : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    intro n w hw
    rw [mem_ball_zero_iff] at hw ⊢
    have hδn := hδ₀ n
    have hrw : δ n * ‖w‖ < 1 - ‖z n‖ := by
      have := mul_lt_mul_of_pos_left hw hδn
      rwa [hrdef, mul_div_cancel₀ _ hδn.ne'] at this
    calc ‖z n + (δ n : ℂ) * w‖ ≤ ‖z n‖ + ‖(δ n : ℂ) * w‖ := norm_add_le _ _
      _ = ‖z n‖ + δ n * ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδn]
      _ < 1 := by linarith
  have hfe : ∀ n, IsFiniteEnergyCurve H J (ball 0 (r n)) (f n) := by
    intro n
    obtain ⟨h1, -⟩ := rescale_isFiniteEnergyCurve H hH J hJ (ball 0 1) isOpen_ball (u (φ n))
      (hfin _) (z n) (δ n) (hδ₀ n) (Real.exp (2 * c n)) (Real.exp_pos _)
    have e1 : (fun w => Real.exp (2 * c n) • u (φ n) (z n + δ n • w)) = f n := by
      funext w
      simp only [hfdef, shiftA, Complex.real_smul]
    rw [e1] at h1
    exact fwm_fe_mono H J (fun w hw => by simpa [Complex.real_smul] using hball n w hw) _ h1
  have hinj : ∀ n, Set.InjOn (f n) (ball 0 (r n)) := by
    intro n a ha b hb hab
    have hmem : ∀ x ∈ ball (0 : ℂ) (r n),
        z n + (δ n : ℂ) * x ∈ closedBall (0 : ℂ) 1 \ ((∅ : Finset ℂ) : Set ℂ) := fun x hx =>
      ⟨ball_subset_closedBall (hball n x hx), by simp⟩
    have h1 : u (φ n) (z n + δ n * a) = u (φ n) (z n + δ n * b) :=
      smul_right_injective _ (Real.exp_pos (2 * c n)).ne' hab
    have h2 := (hu (φ n)).2.1 (hmem a ha) (hmem b hb) h1
    have h3 : (δ n : ℂ) * a = (δ n : ℂ) * b := add_left_cancel h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hδ₀ n).ne') h3
  have hpi' : ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) (r n), piDs H (f n) w ≠ 0 := by
    filter_upwards [hφ.tendsto_atTop.eventually hpi] with n hn w hw
    have hp := hball n w hw
    have hu0 : ∀ᶠ y in 𝓝 (z n + (δ n : ℂ) * w), u (φ n) y ≠ 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) fun y hy => (hfin _).2.1 y hy
    have hd : DifferentiableAt ℝ (fun y => proj H (u (φ n) y)) (z n + (δ n : ℂ) * w) := by
      have h1 : ContDiffAt ℝ ∞ (u (φ n)) (z n + (δ n : ℂ) * w) :=
        (hfin _).1.contDiffAt (isOpen_ball.mem_nhds hp)
      have h2 : ContDiffAt ℝ ∞ (proj H) (u (φ n) (z n + (δ n : ℂ) * w)) :=
        hprojs.contDiffAt ((isOpen_ne : IsOpen {y : V 1 | y ≠ 0}).mem_nhds ((hfin _).2.1 _ hp))
      exact (h2.comp _ h1).differentiableAt (by simp)
    show piDs H (fun w => shiftA (c n) (u (φ n)) (z n + (δ n : ℂ) * w)) w ≠ 0
    rw [piDs_shiftA_comp_affine H hH (u (φ n)) (c n) (δ n) (z n) w hu0 hd]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hδ₀ n).ne') (hn _ hp)
  have hpos : dlambdaEnergy H (Γ : Set ℂ)ᶜ v ≠ 0 := hvE.ne'
  have hwind : HasWindInfAt H v cylInf 1 1 :=
    hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero H hH J hJ Γ v hvf P hvP
      (fun w hw => by obtain ⟨Q, -, h⟩ := hΓ w hw; exact ⟨Q, h⟩) hpos f r hr
      (fun n => (hfe n).1) (fun n => (hfe n).2.1) hpi' hv
  -- no negative punctures
  have hΓe : Γ = ∅ := by
    by_contra hne
    obtain ⟨w, hw, Pz, -, hend, hcz⟩ :=
      exists_not_isCZAtLeast_three_of_windInf_le_one H hH J hJ Γ
        (Finset.nonempty_iff_ne_empty.2 hne) v hvf P hvP
        (fun w hw => by obtain ⟨Q, hQT, h⟩ := hΓ w hw; exact ⟨Q, (hQ Q hQT).1, h⟩) hpos 1 hwind
        le_rfl
    obtain ⟨Q, hQT, hQe⟩ := hΓ w hw
    have hT := T_eq_of_isNondegenerateEnd H v (cylEndAt w) Pz Q (-1) (by norm_num) hend hQe
    exact hcz (hQ Pz (hT ▸ hQT)).2
  subst hΓe
  have hU : ((↑(∅ : Finset ℂ)) : Set ℂ)ᶜ = Set.univ := by simp
  rw [hU] at hvf hv
  have hfast : IsFastPlane H J v :=
    (isFastPlane_iff_hasWindInfAt_one H hH J hJ v hvf P hP hvP).2 hwind
  exact ⟨hfast, isEmbeddedPlane_of_tendstoCInftyLocOn_of_injOn H hH J hJ v hfast f r hr hfe hinj hv⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0})
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hz : Tendsto z atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, 0 < δ n)
    (hv : JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
      (Γ : Set ℂ)ᶜ)
    (hvf : IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v) (hvP : IsNondegenerateEnd H v cylInf P 1)
    (hvE : 0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v)
    (hΓ : ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1)) :
    IsFastPlane H J v ∧ IsEmbeddedPlane v :=
  isFastPlane_and_isEmbeddedPlane_of_rescaled_limit_aux H hH J hJ P hP e z₀ he C hC hQ u hu hdis hconv hpi φ hφ z δ c Γ v hz hδ hδ₀ hv hvf hvP hvE hΓ
