-- Prove2me | solution 1 for FiniteEnergyPlane.eq_of_halfPlane_dlambdaEnergy_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T18:06:58.245015+00:00
-- url     : https://prove2.me/submissions/523f4b41-a3ff-4b36-a590-06997c1d3601

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_34.hex_f1.Thm_FiniteEnergyPlane_energyDensity_nonneg
import Theorems.hex_a2.hex_c6.Thm_FiniteEnergyPlane_laplacian_aCoord_eq_dlambdaDensity
import Theorems.hex_f8.hex_f3.Thm_FiniteEnergyPlane_fderiv_eq_zero_of_dlambdaDensity_eq_zero
import Theorems.hex_b7.hex_21.Thm_FiniteEnergyPlane_ds_aCoord_eq_liouville_dt_proj
import Theorems.hex_ea.hex_df.Thm_FiniteEnergyPlane_exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane
import Theorems.hex_50.hex_25.Thm_FiniteEnergyPlane_exists_admissible_le_deriv

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff ENNReal

set_option linter.all false
set_option autoImplicit false


namespace FiniteEnergyPlane.BPHL

theorem hl_main {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw₀ : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hS : ∀ x : ℝ, w x ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → w z₁ = w z₂ := by
  set K := {z : ℂ | 0 ≤ z.im} with hK
  set U := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUK : U ⊆ K := fun z (hz : 0 < z.im) => (le_of_lt hz : 0 ≤ z.im)
  obtain ⟨-, hPc, hAc, hrel, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hwU : ContDiffOn ℝ ∞ w U := hw.mono hUK
  have hw0U : ∀ z ∈ U, w z ≠ 0 := fun z hz => hw₀ z (hUK hz)
  have hcurve : IsFiniteEnergyCurve H J U w := ⟨hwU, hw0U, hhol, hE⟩
  obtain ⟨-, hnnD, -, -⟩ := energyDensity_nonneg H hH J hJ U hUo w hcurve
  set a : ℂ → ℝ := fun z => aCoord H (w z) with ha
  set ψ : ℂ → V n := fun z => proj H (w z) with hψ
  have haK : ContDiffOn ℝ ∞ a K := hAc.comp hw (fun z hz => hw₀ z hz)
  have hψU : ContDiffOn ℝ ∞ ψ U := hPc.comp hwU (fun z hz => hw0U z hz)
  -- the dλ-density vanishes on U
  have hfc : ContinuousOn (fderiv ℝ ψ) U := hψU.continuousOn_fderiv_of_isOpen hUo (by simp)
  have hdsc : ContinuousOn (fun z => ds ψ z) U := hfc.clm_apply continuousOn_const
  have hdtc : ContinuousOn (fun z => dt ψ z) U := hfc.clm_apply continuousOn_const
  have hcont : ContinuousOn (fun z => dlambdaDensity H w z) U := by
    simp only [dlambdaDensity, omega0, dot]
    apply continuousOn_finset_sum
    intro k _
    apply ContinuousOn.mul
    · simp only [j0]
      split_ifs
      · exact ((continuous_apply _).comp_continuousOn hdsc).neg
      · exact (continuous_apply _).comp_continuousOn hdsc
    · exact (continuous_apply _).comp_continuousOn hdtc
  have hd0 : ∀ z ∈ U, dlambdaDensity H w z = 0 := by
    have hc2 : ContinuousOn (fun z => ENNReal.ofReal (dlambdaDensity H w z)) U :=
      ENNReal.continuous_ofReal.comp_continuousOn hcont
    have hae : (fun z => ENNReal.ofReal (dlambdaDensity H w z)) =ᵐ[volume.restrict U] 0 :=
      (lintegral_eq_zero_iff' (hc2.aemeasurable hUo.measurableSet)).1 hzero
    have heq := Measure.eqOn_open_of_ae_eq hae hUo hc2 continuousOn_const
    intro z hz
    have h1 : ENNReal.ofReal (dlambdaDensity H w z) = 0 := heq hz
    rw [ENNReal.ofReal_eq_zero] at h1
    exact le_antisymm h1 (hnnD z hz)
  -- a is harmonic on U
  obtain ⟨-, hlap⟩ := laplacian_aCoord_eq_dlambdaDensity H hH J hJ U hUo w hwU hw0U hhol
  have hharm : InnerProductSpace.HarmonicOnNhd a U := by
    intro z hz
    refine ⟨((haK.mono hUK).contDiffAt (hUo.mem_nhds hz)).of_le
      (WithTop.coe_le_coe.2 le_top), ?_⟩
    filter_upwards [hUo.mem_nhds hz] with y hy
    rw [hlap y hy, hd0 y hy]
    rfl
  -- a vanishes on ℝ
  have hscale : ∀ y : V n, y ≠ 0 → H y = 1 → scaleToS H y = 1 := by
    intro y hy0 hy
    unfold scaleToS
    split_ifs with h
    · exact (hH.2.1 y hy0).unique (Classical.choose_spec h) ⟨one_pos, by simpa using hy⟩
    · rfl
  have h0 : ∀ x : ℝ, a x = 0 := by
    intro x
    simp only [ha, aCoord]
    rw [hscale _ (hw₀ x (by simp)) (hS x)]
    simp
  have hCa : ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ a z‖ ≤ C := by
    intro z hz
    have h1 := hgrad z hz
    unfold gradNorm at h1
    have h2 := norm_nonneg (fderiv ℝ (fun z => proj H (w z)) z)
    linarith
  obtain ⟨β, hβ⟩ :=
    exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane a (haK.of_le (by simp)) hharm h0 C hCa
  have hDa : ∀ z ∈ U, fderiv ℝ a z = β • Complex.imCLM := by
    intro z hz
    have heq : a =ᶠ[𝓝 z] fun z => β * z.im := by
      filter_upwards [hUo.mem_nhds hz] with y hy
      exact hβ y (hUK hy)
    rw [heq.fderiv_eq]
    have := (Complex.imCLM.hasFDerivAt (x := z)).const_mul β
    simpa using this.fderiv
  -- the energy density on U
  have hED : ∀ φ : ℝ → ℝ, ∀ z ∈ U, energyDensity H φ w z = deriv φ (a z) * β ^ 2 := by
    intro φ z hz
    obtain ⟨c1, c2⟩ := ds_aCoord_eq_liouville_dt_proj H hH J hJ w z (hhol z hz).1 (hw0U z hz)
      (hhol z hz).2
    have hds : ds a z = 0 := by simp [ds, hDa z hz]
    have hdt : dt a z = β := by simp [dt, hDa z hz]
    have hd := hd0 z hz
    simp only [dlambdaDensity] at hd
    have l1 : liouville (proj H (w z)) (dt (fun z => proj H (w z)) z) = 0 := by
      rw [← c1]; exact hds
    have l2 : liouville (proj H (w z)) (ds (fun z => proj H (w z)) z) = -β := by
      have : dt a z = dt (fun z => aCoord H (w z)) z := rfl
      linarith
    simp only [energyDensity]
    rw [l1, l2, hd]
    have : dt (fun z => aCoord H (w z)) z = β := hdt
    rw [this]
    ring
  -- the slope vanishes
  have hβ0 : β = 0 := by
    by_contra hne
    obtain ⟨φ, hφ, c, hc, hφc⟩ := exists_admissible_le_deriv
    have hb : 0 < |β| := abs_pos.2 hne
    set δ : ℝ := 1 / |β| with hδ
    have hδpos : 0 < δ := by positivity
    set S := Complex.im ⁻¹' Ioo 0 δ with hSdef
    have hSU : S ⊆ U := fun z hz => hz.1
    have hSm : MeasurableSet S := measurableSet_Ioo.preimage Complex.measurable_im
    have hvol : volume S = ⊤ := by
      have : S = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioo 0 δ) := by
        ext z; simp [hSdef]
      rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ, Real.volume_Ioo,
        ENNReal.top_mul]
      simpa using hδpos
    have hpt : ∀ z ∈ S, ENNReal.ofReal (c * β ^ 2) ≤ ENNReal.ofReal (energyDensity H φ w z) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      rw [hED φ z (hSU hz)]
      have hz1 : |a z| < 1 := by
        rw [hβ z (le_of_lt hz.1), abs_mul, abs_of_pos hz.1]
        have := hz.2
        calc |β| * z.im < |β| * δ := mul_lt_mul_of_pos_left this hb
          _ = 1 := by rw [hδ]; field_simp
      have := hφc _ hz1
      have hb2 : 0 ≤ β ^ 2 := sq_nonneg _
      nlinarith
    have hlow : ⊤ ≤ energy H U w := by
      calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (c * β ^ 2) * volume S := by
            rw [hvol, ENNReal.mul_top]
            rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
            have : 0 < β ^ 2 := by positivity
            positivity
        _ = ∫⁻ z in S, ENNReal.ofReal (c * β ^ 2) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in S, ENNReal.ofReal (energyDensity H φ w z) := setLIntegral_mono' hSm hpt
        _ ≤ ∫⁻ z in U, ENNReal.ofReal (energyDensity H φ w z) := lintegral_mono_set hSU
        _ ≤ energy H U w :=
            le_iSup₂ (f := fun φ (_ : Admissible φ) =>
              ∫⁻ z in U, ENNReal.ofReal (energyDensity H φ w z)) φ hφ
    exact absurd (top_le_iff.1 hlow) (ne_of_lt hE)
  -- w is constant on U, hence on K
  have hDu : ∀ z ∈ U, fderiv ℝ w z = 0 := fun z hz =>
    fderiv_eq_zero_of_dlambdaDensity_eq_zero H hH J hJ w z (hhol z hz).1 (hw0U z hz) (hhol z hz).2
      (by rw [hDa z hz, hβ0, zero_smul]) (hd0 z hz)
  have hIU : Complex.I ∈ U := by simp [hU]
  have hcU : ∀ z ∈ U, w z = w Complex.I := fun z hz =>
    hUo.is_const_of_fderiv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
      (hwU.differentiableOn (by simp)) (fun z hz => hDu z hz) hz hIU
  have heq : EqOn w (fun _ => w Complex.I) K :=
    Set.EqOn.of_subset_closure (s := U) hcU hw.continuousOn continuousOn_const hUK
      (by rw [hU, Complex.closure_setOfPred_lt_im])
  intro z₁ z₂ h₁ h₂
  rw [heq h₁, heq h₂]

end FiniteEnergyPlane.BPHL

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw₀ : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hS : ∀ x : ℝ, w x ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → w z₁ = w z₂ :=
  FiniteEnergyPlane.BPHL.hl_main H hH J hJ w hw hw₀ hhol hE hS C hgrad hzero
