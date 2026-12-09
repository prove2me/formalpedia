-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.cutoffPrimitiveAverageGeneratorDomain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:07:57.454895+00:00
-- url     : https://prove2.me/submissions/ce4a1319-024d-49c1-9b44-782802332bd3

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_9b.hex_8d.Thm_Renaud2019_Parisian_Bridges_positiveShiftAverageContDiff
import Theorems.hex_e3.hex_a2.Thm_Renaud2019_Parisian_Bridges_continuousShiftIntegralBound
import Theorems.hex_49.hex_78.Thm_Renaud2019_Parisian_Bridges_continuousPrimitiveGeneratorFromFit
import Theorems.hex_7b.hex_02.Thm_Renaud2019_Parisian_Bridges_primitiveDerivativeUnderShiftAverage
import Theorems.hex_e6.hex_29.Thm_Renaud2019_Parisian_Bridges_compactContinuousDerivativeLipschitz
import Theorems.hex_94.hex_a4.Thm_Renaud2019_Parisian_Bridges_integrableJumpEnvelopeOnBand
import Theorems.hex_ff.hex_aa.Thm_Renaud2019_Parisian_Bridges_shiftedJumpProductIntegrable
import Theorems.hex_0d.hex_f6.Thm_Renaud2019_Parisian_Bridges_averageGeneratorDerivativeOfDomain
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g ρ : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hρ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρS : ∀ t ∉ Ioo 0 ε, ρ t = 0) (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hF : ∀ y, HasDerivAt F (g y) y) (hg : Continuous g) (hSg : HasCompactSupport g)
    (MF : ℝ≥0) (hLF : LipschitzWith MF F)
    (N M : ℝ) (hN : 0 ≤ N) (hM : 0 ≤ M) (hNb : ∀ y, ‖F y‖ ≤ N) (hMb : ∀ y, ‖g y‖ ≤ M)
    (hFit : ¬ L.BoundedVariation → ContDiff ℝ 1 g) :
    let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
    (∀ y, IntegrableOn (fun t => ρ t*(L.generator F (y+t))) (Ioo 0 ε)) ∧
    ∀ x, HasDerivAt (A (L.generator F)) (L.generator (A g) x) x := by
  dsimp only
  let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
  let m := ∫ t in Ioo (0:ℝ) ε, |ρ t|
  have hm : 0 ≤ m := integral_nonneg (fun _ => abs_nonneg _)
  have hc : Continuous F := hLF.continuous
  have hmρ := hρ.continuous.measurable
  obtain ⟨hFi,hFbound⟩ := Renaud2019.Parisian.Bridges.continuousShiftIntegralBound F ρ ε hc hmρ hρI
  obtain ⟨hgi,hGbound⟩ := Renaud2019.Parisian.Bridges.continuousShiftIntegralBound g ρ ε hg hmρ hρI
  obtain ⟨hΓF,hΓFi,hΓEnv⟩ :=
    Renaud2019.Parisian.Bridges.continuousPrimitiveGeneratorFromFit L F g N hN hNb hg hF hFit
  refine ⟨(Renaud2019.Parisian.Bridges.continuousShiftIntegralBound (L.generator F)
    ρ ε hΓF hmρ hρI).1,?_⟩
  intro x
  have hAg : ContDiff ℝ 2 (A g) :=
    (Renaud2019.Parisian.Bridges.positiveShiftAverageContDiff ρ g ε hε hρ hρS hg.locallyIntegrable).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hAg₁ : ContDiff ℝ 1 (A g) := hAg.of_le (by norm_num)
  have hAD := (Renaud2019.Parisian.Bridges.primitiveDerivativeUnderShiftAverage F g ρ ε x hmρ hρI
    hF hg.measurable MF hLF hFi).1
  have hAFi := (Renaud2019.Parisian.Bridges.continuousPrimitiveGeneratorFromFit L (A F) (A g)
    (N*m) (mul_nonneg hN hm) (hFbound N hNb) hAg.continuous hAD (fun _ => hAg₁)).2.1
  have hAgd : ContDiff ℝ 1 (deriv (A g)) := by
    have h2 : (1:WithTop ℕ∞)+1 = 2 := by decide
    have H : ContDiff ℝ ((1:WithTop ℕ∞)+1) (A g) := h2.symm ▸ hAg
    exact H.deriv'
  have hAgEnv := Renaud2019.Parisian.Bridges.integrableJumpEnvelopeOnBand L (A g)
    (x-1) (x+1) 1 (M*m) zero_lt_one le_rfl (mul_nonneg hM hm)
    (fun y _ => hAg.differentiable (by norm_num) y) (hAg.continuous_deriv (by norm_num)).continuousOn
    (fun _ y _ => hAgd.differentiable (by norm_num) y) (fun _ => hAgd.continuous_deriv_one.continuousOn)
    (fun y _ => hGbound M hMb y)
  let S := Icc (x-1) (x+1)
  have hxS : x ∈ S := ⟨by linarith,by linarith⟩
  have hS : S ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hν := levy_negative_jump_measure_sFinite L
  have hGauss (h : L.σ ≠ 0) :
      ∃ M₁ : ℝ≥0, LipschitzWith M₁ g ∧ ∀ y ≠ 0, DifferentiableAt ℝ g y := by
    have H := hFit (fun hb => h hb.1)
    obtain ⟨Q,hQ⟩ := Renaud2019.Parisian.Bridges.compactContinuousDerivativeLipschitz g H hSg
    exact ⟨Q,hQ,fun y _ => H.differentiable (by norm_num) y⟩
  have he : deriv F = g := funext (fun z => (hF z).deriv)
  have hσ : Continuous (fun z => L.σ^2/2*iteratedDeriv 2 F z) := by
    by_cases h : L.σ = 0
    · simpa only [h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul] using
        (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
    · have h' : ¬ L.BoundedVariation := fun H => h H.1
      simp only [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,iteratedDeriv_zero,he]
      exact continuous_const.mul (hFit h').continuous_deriv_one
  have hσi := (Renaud2019.Parisian.Bridges.continuousShiftIntegralBound
    (fun z => L.σ^2/2*iteratedDeriv 2 F z) ρ ε hσ hmρ hρI).1
  have hProduct (y : ℝ) : Integrable
      (fun z : ℝ × ℝ => ρ z.2*SpectrallyNegativeLevy.generatorIntegrand F (y+z.2) z.1)
      ((L.ν.restrict (Iio (0:ℝ))).prod ((volume : Measure ℝ).restrict (Ioo 0 ε))) := by
    obtain ⟨w,hmw,hw,hWB⟩ := hΓEnv y (y+ε)
    exact Renaud2019.Parisian.Bridges.shiftedJumpProductIntegrable L F ρ w ε y
      hc.measurable hmρ hmw hw hρI hν
      (fun t ht z hz => hWB (y+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ z hz)
  obtain ⟨w,_,hi,hw⟩ := hAgEnv
  exact Renaud2019.Parisian.Bridges.averageGeneratorDerivativeOfDomain L F g ρ ε x S hxS hS hmρ hρI
    hF hg.measurable MF hLF hFi hgi hGauss (fun y _ => hσi y) (fun y _ => hProduct y) hν
    hAg (hAFi x) ⟨w,hi,hw⟩
