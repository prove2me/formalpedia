-- Prove2me | solution 1 for Kyprianou.Ch07.unitBandFullyCompensatedModelWithMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T09:59:19.292176+00:00
-- url     : https://prove2.me/submissions/61c9e0fb-53a1-4a44-b38d-dec3d2b2a2cc

import Mathlib
import Theorems.hex_8f.hex_c8.Thm_Kyprianou_Ch07_pureJumpModelWithIntegrableLargeJumpMeanV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false


theorem solution (Pi : Measure ℝ) (mu : ℝ)
    (hPi : ProbabilityTheory.IsLevyMeasure Pi)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (X : NNReal → Ω → ℝ) (b : ℝ),
          IsRealLevyProcess P X ∧ IsLevyKhintchineTriplet P X b 0 Pi ∧
          Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧
          ∀ θ : ℝ,
            Integrable (fun x : ℝ => Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
              Complex.I * (↑(θ*x):ℂ)) Pi ∧
            ∀ t : NNReal, (∫ w, Complex.exp (Complex.I * (↑(θ*X t w):ℂ)) ∂P) =
              Complex.exp ((t:ℝ) * (Complex.I*(↑(θ*mu):ℂ) +
                ∫ x, Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 - Complex.I * (↑(θ*x):ℂ) ∂Pi)) := by
  classical
  let A : Set ℝ := {x | 1 ≤ |x|}
  let S : Set ℝ := {x | |x| < 1}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  have hS : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
  have hAS : A = Sᶜ := by ext x; simp [A,S,not_lt]
  have hBand : ∀ᵐ x ∂Pi, x ∈ Icc (-1:ℝ) 1 := by
    exact ae_iff.mpr hSupp
  have hAfin : Pi A < ⊤ := by
    have hle : Pi A ≤ ∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
      calc
        Pi A = ∫⁻ x in A, (1:ENNReal) ∂Pi := by simp
        _ = ∫⁻ x in A, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          have hx' : 1 ≤ |x| := hx
          have hs : 1 ≤ x^2 := by nlinarith [sq_abs x]
          simp [min_eq_left hs]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    exact hle.trans_lt hPi.2
  letI : IsFiniteMeasure (Pi.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  have hFirst : Integrable (fun x : ℝ => x) (Pi.restrict A) := by
    apply (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [ae_mono Measure.restrict_le_self hBand] with x hx
    simpa [Real.norm_eq_abs] using abs_le.mpr hx
  let b := mu - ∫ x in A, x ∂Pi
  obtain ⟨Ω',m',Q,hQ,Y,hY,hTY,hYint,hYmean⟩ :=
    Kyprianou.Ch07.pureJumpModelWithIntegrableLargeJumpMeanV1 b Pi hPi hFirst
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ

  refine ⟨Ω',m',Q,hQ,Y,b,hY,hTY,hYint,?_,?_⟩
  · change (∫ w, Y 1 w ∂Q) = mu
    rw [hYmean]
    unfold b
    ring
  intro θ
  let c : ℂ := Complex.I * (θ:ℂ)
  let g (x : ℝ) := Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
    (if |x| < 1 then Complex.I * (↑(θ*x):ℂ) else 0)
  let j (x : ℝ) := A.indicator (fun x => c*(x:ℂ)) x
  have hg : Integrable g Pi := hTY.2.2.1 θ
  have hj : Integrable j Pi := by
    apply (integrable_indicator_iff hA).mpr
    exact hFirst.ofReal.const_mul c
  have hfun : (fun x : ℝ => Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
      Complex.I * (↑(θ*x):ℂ)) = fun x => g x - j x := by
    funext x
    by_cases h : |x| < 1
    · simp [g,j,A,not_le.mpr h,h]
    · have hh : 1 ≤ |x| := le_of_not_gt h
      simp [g,j,A,hh,h,c]
      push_cast
      ring
  have hjint : (∫ x, j x ∂Pi) = c * ((∫ x in A, x ∂Pi):ℂ) := by
    rw [show j = A.indicator (fun x => c*(x:ℂ)) by rfl,integral_indicator hA,integral_const_mul,integral_complex_ofReal]
  refine ⟨hfun ▸ hg.sub hj,?_⟩
  intro t
  rw [hTY.2.2.2 t θ,hfun,integral_sub hg hj,hjint]
  apply congrArg Complex.exp
  simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_mul, zero_div, sub_zero]

  have hb : b + (∫ x in A, x ∂Pi) = mu := by unfold b; ring
  have hbc : ((b:ℝ):ℂ) + ((∫ x in A, x ∂Pi : ℝ):ℂ) = (mu:ℂ) := by exact_mod_cast hb
  rw [integral_complex_ofReal]
  unfold g c
  push_cast
  linear_combination ((t:ℝ):ℂ) * Complex.I * (θ:ℂ) * hbc
