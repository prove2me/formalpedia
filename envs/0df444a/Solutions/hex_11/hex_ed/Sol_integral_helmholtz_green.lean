-- Prove2me | solution 1 for integral_helmholtz_green
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:49:01.136388+00:00
-- url     : https://prove2.me/submissions/c23751c7-8267-4d0d-ae6b-c06909476314

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_92.hex_c9.Thm_laplacian_eq_fderiv_fderiv
public import Theorems.hex_f7.hex_2e.Thm_continuous_fderiv_fderiv_of_contDiff
public import Theorems.hex_84.hex_77.Thm_integral_laplacian_mul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} {Ω A : Set ℂ} (hΩ : IsOpen Ω) (hA : IsCompact A)
    (hAΩ : A ⊆ Ω) {w : ℂ → ℂ} (hw : ContDiff ℝ 2 w) (hwA : ∀ z ∉ A, w z = 0) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ Ω) :
    ∫ z, (Laplacian.laplacian w z + (k : ℂ) ^ 2 * w z) * φ z = 0 := by
  -- a cutoff equal to `1` near `A`, supported in `Ω`
  obtain ⟨δ, hδ, hδΩ⟩ := hA.exists_cthickening_subset_open hΩ hAΩ
  have hAint : A ⊆ interior (cthickening δ A) :=
    (self_subset_thickening hδ A).trans
      (interior_maximal (thickening_subset_cthickening δ A) isOpen_thickening)
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ)
    (n := 2) hA.isClosed hAint
  have hfc : ContDiff ℝ 2 (f : ℂ → ℝ) := f.contMDiff.contDiff
  set ψ : ℂ → ℂ := fun x => (f x : ℂ) * φ x with hψdef
  have hcl : IsClosed (cthickening δ A) := isClosed_cthickening
  have hψ : ContDiff ℝ 2 ψ := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ Ω
    · exact (ofRealCLM.contDiff.comp hfc).contDiffAt.mul
        (hφ.1.contDiffAt (hΩ.mem_nhds hx))
    · have hxA : x ∉ cthickening δ A := fun h => hx (hδΩ h)
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hxA] with y hy
      simp [ψ, hf0 y hy]
  have hψA : ∀ x ∈ A, ψ =ᶠ[𝓝 x] φ := fun x hx => by
    filter_upwards [hf1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [ψ, hy]
  have hwc : HasCompactSupport w := HasCompactSupport.intro hA hwA
  have hwz : ∀ x ∉ A, Laplacian.laplacian w x = 0 := fun x hx => by
    have : w =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hx] with y hy using hwA y hy
    rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
    simp [laplacian_eq_fderiv_fderiv]
  -- replace `φ` by `ψ`
  have step1 : ∫ z, (Laplacian.laplacian w z + (k : ℂ) ^ 2 * w z) * φ z =
      ∫ z, (Laplacian.laplacian w z + (k : ℂ) ^ 2 * w z) * ψ z := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · simp only [(hψA x hx).eq_of_nhds]
    · simp [hwz x hx, hwA x hx]
  have hΔw : Continuous (Laplacian.laplacian w) := by
    have : Laplacian.laplacian w = fun x =>
        fderiv ℝ (fderiv ℝ w) x 1 1 + fderiv ℝ (fderiv ℝ w) x I I := by
      funext x; exact laplacian_eq_fderiv_fderiv w x
    rw [this]
    have hc := continuous_fderiv_fderiv_of_contDiff hw
    exact ((hc.clm_apply continuous_const).clm_apply continuous_const).add
      ((hc.clm_apply continuous_const).clm_apply continuous_const)
  have hΔwc : HasCompactSupport (Laplacian.laplacian w) :=
    HasCompactSupport.intro hA hwz
  have step2 : ∫ z, (Laplacian.laplacian w z + (k : ℂ) ^ 2 * w z) * ψ z =
      ∫ z, w z * (Laplacian.laplacian ψ z + (k : ℂ) ^ 2 * ψ z) := by
    simp_rw [add_mul, mul_add]
    rw [integral_add, integral_add, integral_laplacian_mul hw hψ hwc]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    · have hΔψ : Continuous (Laplacian.laplacian ψ) := by
        have : Laplacian.laplacian ψ = fun x =>
            fderiv ℝ (fderiv ℝ ψ) x 1 1 + fderiv ℝ (fderiv ℝ ψ) x I I := by
          funext x; exact laplacian_eq_fderiv_fderiv ψ x
        rw [this]
        have hc := continuous_fderiv_fderiv_of_contDiff hψ
        exact ((hc.clm_apply continuous_const).clm_apply continuous_const).add
          ((hc.clm_apply continuous_const).clm_apply continuous_const)
      exact (hw.continuous.mul hΔψ).integrable_of_hasCompactSupport hwc.mul_right
    · exact (hw.continuous.mul (continuous_const.mul hψ.continuous)).integrable_of_hasCompactSupport
        hwc.mul_right
    · exact (hΔw.mul hψ.continuous).integrable_of_hasCompactSupport hΔwc.mul_right
    · exact ((continuous_const.mul hw.continuous).mul hψ.continuous).integrable_of_hasCompactSupport
        (hwc.mul_left.mul_right)
  rw [step1, step2]
  have : ∀ z, w z * (Laplacian.laplacian ψ z + (k : ℂ) ^ 2 * ψ z) = 0 := fun z => by
    by_cases hz : z ∈ A
    · rw [(InnerProductSpace.laplacian_congr_nhds (hψA z hz)).eq_of_nhds, (hψA z hz).eq_of_nhds, hφ.2 z (hAΩ hz),
        mul_zero]
    · rw [hwA z hz, zero_mul]
  simp [this]
