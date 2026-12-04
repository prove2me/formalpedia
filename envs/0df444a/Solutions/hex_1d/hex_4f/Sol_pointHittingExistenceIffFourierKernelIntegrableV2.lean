-- Prove2me | solution 1 for pointHittingExistenceIffFourierKernelIntegrableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:48:50.290857+00:00
-- url     : https://prove2.me/submissions/fa5570c4-9ed1-4ea6-bab7-cf86fbf2437c

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Theorems.hex_f4.hex_e1.Thm_positivePointHittingIffUnitResolventHasLocalMassBoundV1
import Theorems.hex_ae.hex_9b.Thm_nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    {x : ℝ | 0 < P {w : Omega | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty ↔ Integrable (fun θ : ℝ => ((1 : ℂ) / (1 + Psi θ)).re) volume := by
  have unitExponentialObservationCharacteristicLawV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (Psi : ℝ → ℂ)
      (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
      (hPsi : ∀ (t : NNReal) (θ : ℝ),
        (∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t w : ℂ)) ∂P) =
          Complex.exp (-((t : ℝ) : ℂ) * Psi θ)) :
      ∃ (M : Measure ℝ) (_ : IsProbabilityMeasure M),
        (∀ θ, charFun M θ = (1 + Psi θ)⁻¹) ∧
        ∀ B : Set ℝ, MeasurableSet B → M B =
          ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1 := by
    let V : Measure ℝ := expMeasure 1
    letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
    let Q : Measure (ℝ × Ω) := V.prod P
    obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let Z (tw : ℝ × Ω) := E ((fun t => X t tw.2), tw.1.toNNReal)
    have hZ : Measurable Z :=
      hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_snd).prodMk
        (measurable_real_toNNReal.comp measurable_fst))
    have hZX : ∀ᵐ w ∂P, ∀ t : ℝ, Z (t,w) = X t.toNNReal w :=
      hX.2.2.2.2.mono (fun w hw t => hEval _ (fun u => (hw u).1) _)
    let M := Q.map Z
    have hM : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hZ.aemeasurable
    refine ⟨M,hM,?_,?_⟩
    · intro θ
      let f (x : ℝ) := Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)
      have hf : Measurable f := by fun_prop
      have hnorm (x : ℝ) : ‖f x‖ = 1 := by simp [f, Complex.norm_exp, Complex.mul_re,Complex.mul_im]
      have hFi : Integrable (f ∘ Z) Q := by
        apply (integrable_const (μ := Q) (1 : ℝ)).mono' (hf.comp hZ).aestronglyMeasurable
        exact Filter.Eventually.of_forall (fun w => (hnorm (Z w)).le)
      have hP0 : 0 ≤ (Psi θ).re := by
        have hh := congrArg norm (hPsi 1 θ)
        simp only [NNReal.coe_one, Complex.ofReal_one, neg_mul, one_mul, Complex.norm_exp,
          Complex.neg_re] at hh
        have he : ‖∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X 1 w : ℂ)) ∂P‖ ≤ 1 := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          simp [Complex.norm_exp, Complex.mul_re,Complex.mul_im]
        exact neg_nonpos.mp (Real.exp_le_one_iff.mp (hh ▸ he))
      have hV0 : ∀ᵐ t : ℝ ∂V, 0 ≤ t := by
        rw [ae_iff]
        rw [show {a : ℝ | ¬0 ≤ a} = Iio 0 by ext a; exact not_le]
        unfold V expMeasure gammaMeasure
        rw [withDensity_apply _ measurableSet_Iio]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
        exact exponentialPDF_of_neg ht
      rw [charFun_apply_real]
      change (∫ x, f x ∂Q.map Z) = _
      rw [integral_map hZ.aemeasurable hf.aestronglyMeasurable]
      have hprod : (∫ tw, f (Z tw) ∂Q) = ∫ t, ∫ w, f (Z (t,w)) ∂P ∂V := integral_prod _ hFi
      rw [hprod]
      have heq : (∫ t, ∫ w, f (Z (t,w)) ∂P ∂V) =
          ∫ t, Complex.exp (-(Psi θ) * (t : ℂ)) ∂V := by
        apply integral_congr_ae
        filter_upwards [hV0] with t ht
        have hi : (∫ w, f (Z (t,w)) ∂P) =
            ∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t.toNNReal w : ℂ)) ∂P := by
          apply integral_congr_ae
          filter_upwards [hZX] with w hw
          rw [hw t]
          unfold f
          congr 1
          ring
        rw [hi, hPsi, Real.coe_toNNReal t ht]
        congr 1
        ring
      rw [heq]
      simpa using Kyprianou.Ch06.exponentialClockComplexLaplaceTransform 1 (by norm_num) (Psi θ) hP0
    · intro B hB
      let g (z : ℝ × Ω) : ENNReal := (Z ⁻¹' B).indicator 1 z
      rw [Measure.map_apply hZ hB, ← lintegral_indicator_one (hZ hB)]
      change (∫⁻ z, g z ∂Q) = _
      have hg : Measurable g := measurable_const.indicator (hZ hB)
      rw [show Q = V.prod P from rfl, lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr
      intro t
      change (∫⁻ y, g (t,y) ∂P) = P ((X t.toNNReal) ⁻¹' B)
      rw [← lintegral_indicator_one ((hX.1 t.toNNReal) hB)]
      apply lintegral_congr_ae
      filter_upwards [hZX] with w hw
      by_cases hx : X t.toNNReal w ∈ B
      · have hz : (t,w) ∈ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
        simp only [g,Set.indicator_of_mem hz,Set.indicator_of_mem (show w ∈ X t.toNNReal ⁻¹' B from hx)]
        rfl
      · have hz : (t,w) ∉ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
        simp only [g,Set.indicator_of_notMem hz,Set.indicator_of_notMem (show w ∉ X t.toNNReal ⁻¹' B from hx)]
  have hp (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t w : ℂ)) ∂P) =
        Complex.exp (-((t : ℝ) : ℂ) * Psi θ) := by
    rw [←hPsi t θ]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    push_cast
    ring_nf
  obtain ⟨M,hM,hChar,hLaw⟩ := unitExponentialObservationCharacteristicLawV2 P X Psi hX hp
  letI : IsProbabilityMeasure M := hM
  have hP (θ : ℝ) : 0 ≤ (Psi θ).re := by
    have hh := congrArg norm (hp 1 θ)
    simp only [NNReal.coe_one, Complex.ofReal_one, neg_mul, one_mul, Complex.norm_exp,
      Complex.neg_re] at hh
    have he : ‖∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X 1 w : ℂ)) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp (hh ▸ he))
  have hPos (θ : ℝ) : 0 ≤ (charFun M θ).re := by
    rw [hChar,Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    rw [Complex.add_re,Complex.one_re]
    linarith [hP θ]
  have hEq : (fun θ : ℝ => (charFun M θ).re) = fun θ : ℝ => ((1:ℂ)/(1+Psi θ)).re := by
    funext θ
    simp [hChar,one_div]
  rw [← hEq]
  exact (positivePointHittingIffUnitResolventHasLocalMassBoundV1 P X hX hNonCompound M hLaw).trans
    (nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1 M hPos).symm
