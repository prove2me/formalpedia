-- Prove2me | solution 1 for actualBivariateLadderLawRealAndCharacteristicSpecializationsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:19:45.141176+00:00
-- url     : https://prove2.me/submissions/b15b74f2-6506-48cf-adc9-7a6ae1ac6bf7

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b)) :
    (∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a * ((t.untopD 0 : NNReal):ℝ) -
          b * runningMaximum X (t.untopD 0) w) ∂P) =
        Real.exp (-(r:ℝ)*(κ (a:ℂ) (b:ℂ)).re)) ∧
      (∀ (r : NNReal) (θ : ℝ),
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp
          (Complex.I * (θ:ℂ) * (↑(runningMaximum X (t.untopD 0) w):ℂ)) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ 0 (-(Complex.I*(θ:ℂ))))) := by
  constructor
  · intro a b ha hb r
    let f (w : Ω) : ℝ := let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Real.exp (-a * ((t.untopD 0 : NNReal):ℝ) -
        b * runningMaximum X (t.untopD 0) w)
    have hF : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-(↑(r : ℝ) : ℂ)*κ (a:ℂ) (b:ℂ)) := by
      rw [← hκ (a:ℂ) (b:ℂ) (by simpa using ha) (by simpa using hb) r]
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp only [f]
      split_ifs
      · simp
      · rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
    rw [integral_complex_ofReal] at hF
    have hNorm := congrArg (fun z : ℂ => ‖z‖) hF
    have hf : 0 ≤ ∫ w, f w ∂P := integral_nonneg (fun w => by
      dsimp only [f]
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero] using hNorm
  · intro r θ
    rw [← hκ 0 (-(Complex.I*(θ:ℂ))) (by simp) (by simp [Complex.mul_re]) r]
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only
    split_ifs
    · rfl
    · congr 1
      ring

