-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.plancherel_of_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:46:51.216726+00:00
-- url     : https://prove2.me/submissions/a3f5a5c0-dc56-4d46-a061-fe7e0ccbeb92

import Mathlib
open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff
namespace BPTPlanch
lemma innerₗ_flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
  ext x y; simp [real_inner_comm]
lemma mult_formula (h : ℝ → ℂ) (hi : Integrable h) (ψ : ℝ → ℂ) (hψ : Integrable ψ) :
    ∫ ξ, 𝓕 h ξ * ψ ξ = ∫ x, h x * 𝓕 ψ x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hi hψ
  rw [innerₗ_flip] at this
  simp only [smul_eq_mul] at this
  exact this
lemma plancherel_of_L1 (h : ℝ → ℂ) (hi : Integrable h) (h2 : MemLp (𝓕 h) 2) :
    MemLp h 2 ∧ eLpNorm h 2 volume = eLpNorm (𝓕 h) 2 volume := by
  set F2 : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp _
  set u : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ F2
  have hF2 : (F2 : ℝ → ℂ) =ᵐ[volume] 𝓕 h := h2.coeFn_toLp
  have hpair : ∀ φ : 𝓢(ℝ, ℂ), ∫ x, φ x • (u : ℝ → ℂ) x = ∫ x, φ x • h x := by
    intro φ
    have e1 : ∫ x, φ x • (u : ℝ → ℂ) x = Lp.toTemperedDistribution u φ :=
      (Lp.toTemperedDistribution_apply u φ).symm
    rw [e1, ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    have e2 : ∫ x, (𝓕⁻ φ) x • (F2 : ℝ → ℂ) x = ∫ ξ, 𝓕 h ξ * (𝓕⁻ φ) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hF2] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [e2, mult_formula h hi _ (𝓕⁻ φ).integrable]
    congr 1; funext x
    rw [← fourier_coe, FourierInvPair.fourier_fourierInv_eq, smul_eq_mul, mul_comm]
  have hae : (u : ℝ → ℂ) =ᵐ[volume] h := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num))
      hi.locallyIntegrable fun g hg hgs => ?_
    have hgc : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    have hgd : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have := hpair (hgc.toSchwartzMap hgd)
    simp only [smul_eq_mul] at this
    simp only [Complex.real_smul]
    exact this
  have hmem : MemLp h 2 := (Lp.memLp u).ae_eq hae
  refine ⟨hmem, ?_⟩
  have hn : ‖u‖ = ‖F2‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map F2
  rw [Lp.norm_def, Lp.norm_def] at hn
  rw [← eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hF2]
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hn
end BPTPlanch
theorem solution (h : ℝ → ℂ) (hi : Integrable h) (h2 : MemLp (𝓕 h) 2) :
    MemLp h 2 ∧ eLpNorm h 2 volume = eLpNorm (𝓕 h) 2 volume :=
  BPTPlanch.plancherel_of_L1 h hi h2
