-- Prove2me | solution 1 for Kyprianou.Ch07.centeredMomentsAdmitBoundedSpreadLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:08:33.638961+00:00
-- url     : https://prove2.me/submissions/536dbf4f-29fc-469e-bcdc-d3c758425362

import Theorems.hex_d3.hex_4b.Thm_Kyprianou_Ch07_centeredUniformLawShiftMomentsAndSpectralGapV1
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem solution (v w : ℝ) (hv : 0 < v) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂Q, |x| ≤ D) ∧
      (∫ x, x ∂Q)=0 ∧ (∫ x, x^2 ∂Q)=v ∧ (∫ x, x^3 ∂Q)=w ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ θ : ℝ, η ≤ |θ| → ‖charFun Q θ‖ ≤ q := by
  have centeredTwoAtomMomentsV1 (v w : ℝ) (hv : 0 < v) :
      ∃ a b p q : ℝ, 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧ p+q=1 ∧
        p*a+q*(-b)=0 ∧ p*a^2+q*(-b)^2=v ∧ p*a^3+q*(-b)^3=w := by
    let d := w/v
    let s := Real.sqrt (d^2+4*v)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs : s^2 = d^2+4*v := Real.sq_sqrt (by positivity)
    have hsd : |d| < s := by
      have h := (sq_lt_sq₀ (abs_nonneg d) hs0).mp
      apply h
      rw [sq_abs,hs]
      linarith
    let a := (s+d)/2
    let b := (s-d)/2
    have ha : 0 < a := by
      have hh := (abs_lt.mp hsd).1
      dsimp [a]
      linarith
    have hb : 0 < b := by
      have hh := (abs_lt.mp hsd).2
      dsimp [b]
      linarith
    have hab : a*b=v := by
      dsimp [a,b]
      nlinarith only [hs]
    have hn : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
    have hd : a-b=d := by dsimp [a,b]; ring
    refine ⟨a,b,b/(a+b),a/(a+b),ha,hb,div_pos hb (add_pos ha hb),
      div_pos ha (add_pos ha hb),?_,?_,?_,?_⟩
    · field_simp [hn]; ring
    · field_simp [hn]; ring
    · calc
        _ = a*b := by field_simp [hn] <;> ring
        _ = v := hab
    · calc
        _ = a*b*(a-b) := by field_simp [hn] <;> ring
        _ = w := by rw [hab,hd]; dsimp [d]; field_simp [hv.ne'] <;> ring
  have centeredMomentNoiseAlgebraV1 (v w : ℝ) (hv : 0 < v) :
      ∃ a b p q : ℝ, 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧ p+q=1 ∧
        p*a+q*(-b)=0 ∧
        p*(a^2+v/2)+q*((-b)^2+v/2)=v ∧
        p*(a^3+3*a*(v/2))+q*((-b)^3+3*(-b)*(v/2))=w := by
    obtain ⟨a,b,p,q,ha,hb,hp,hq,hs,hm,hv2,hw⟩ := centeredTwoAtomMomentsV1 (v/2) w (by positivity)
    refine ⟨a,b,p,q,ha,hb,hp,hq,hs,hm,?_,?_⟩
    · calc
        _ = (p*a^2+q*(-b)^2) + (p+q)*(v/2) := by ring
        _ = v := by rw [hv2,hs]; ring
    · calc
        _ = (p*a^3+q*(-b)^3)+3*(v/2)*(p*a+q*(-b)) := by ring
        _ = w := by rw [hw,hm]; ring
  have realCharacteristicOfProbabilityMixtureV1
      (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
      let N := ENNReal.ofReal (1-p) • P + ENNReal.ofReal p • Q
      IsProbabilityMeasure N ∧ ∀ θ : ℝ, charFun N θ =
        ((1-p:ℝ):ℂ)*charFun P θ + (p:ℂ)*charFun Q θ := by
    let N := ENNReal.ofReal (1-p) • P + ENNReal.ofReal p • Q
    have hp' : 0 ≤ 1-p := sub_nonneg.mpr hp1
    have hN : IsProbabilityMeasure N := by
      constructor
      simp only [N,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_add hp' hp]
      simp
    refine ⟨hN,?_⟩
    intro θ
    let f (x : ℝ) := Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)
    have hI (M : Measure ℝ) [IsProbabilityMeasure M] : Integrable f M := by
      apply (integrable_const (μ := M) (1:ℝ)).mono' (by dsimp [f]; fun_prop)
      exact Eventually.of_forall fun _ => by simp [f,Complex.norm_exp]
    simp only [charFun_apply_real]
    change (∫ x, f x ∂N) = _
    rw [show N = _+_ from rfl,integral_add_measure
      ((hI P).smul_measure ENNReal.ofReal_ne_top) ((hI Q).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure,ENNReal.toReal_ofReal hp',ENNReal.toReal_ofReal hp,Complex.real_smul]
    rfl
  have realCharacteristicOfTranslationV1 (P : Measure ℝ) (a θ : ℝ) :
      charFun (P.map (fun x : ℝ => a+x)) θ =
        Complex.exp ((θ:ℂ)*(a:ℂ)*Complex.I)*charFun P θ := by
    simp only [charFun_apply_real]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have he : ∀ x : ℝ,
        Complex.exp ((θ:ℂ)*((a+x:ℝ):ℂ)*Complex.I) =
          Complex.exp ((θ:ℂ)*(a:ℂ)*Complex.I)*Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I) := by
      intro x; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [he,integral_const_mul]

  obtain ⟨a,b,p,q,ha,hb,hp,hq,hpq,hm,hv',hw'⟩ := centeredMomentNoiseAlgebraV1 v w hv
  have hp1 : p ≤ 1 := by linarith
  have hqp : q = 1-p := by linarith
  let L := Real.sqrt (3*(v/2))
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hL' : L^2/3 = v/2 := by
    dsimp only [L]; rw [Real.sq_sqrt (by positivity)]; ring
  let U := (ENNReal.ofReal (2*L))⁻¹ • (volume : Measure ℝ).restrict (Icc (-L) L)
  obtain ⟨hU,hUae,hShift,hUGap⟩ := Kyprianou.Ch07.centeredUniformLawShiftMomentsAndSpectralGapV1 L hL
  letI : IsProbabilityMeasure U := hU
  let Y := U.map (fun x : ℝ => -b+x)
  let X := U.map (fun x : ℝ => a+x)
  have hshift (c : ℝ) : Measurable (fun x : ℝ => c+x) := measurable_const.add measurable_id
  have hprob (c : ℝ) : IsProbabilityMeasure (U.map (fun x : ℝ => c+x)) := by
    constructor
    rw [Measure.map_apply (hshift c) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  letI : IsProbabilityMeasure Y := hprob _
  letI : IsProbabilityMeasure X := hprob _
  let Q := ENNReal.ofReal (1-p) • Y + ENNReal.ofReal p • X
  obtain ⟨hQ,hQchar⟩ := realCharacteristicOfProbabilityMixtureV1 Y X p hp.le hp1
  let D := L+max a b
  have hD : 0 ≤ D := add_nonneg hL.le (ha.le.trans (le_max_left _ _))
  have hAE (c : ℝ) (hc : |c| ≤ max a b) : ∀ᵐ x ∂U.map (fun x : ℝ => c+x), |x| ≤ D := by
    apply (ae_map_iff (hshift c).aemeasurable
      (show MeasurableSet {x : ℝ | |x| ≤ D} from measurableSet_le continuous_abs.measurable measurable_const)).2
    filter_upwards [hUae] with x hx
    have he : |c+x| ≤ |c|+|x| := abs_add_le _ _
    exact he.trans (by dsimp [D]; linarith)
  have hX0 : ∀ᵐ x ∂X, |x| ≤ D := hAE a (by rw [abs_of_pos ha]; exact le_max_left _ _)
  have hY0 : ∀ᵐ x ∂Y, |x| ≤ D := hAE (-b) (by rw [abs_neg,abs_of_pos hb]; exact le_max_right _ _)
  have hQ0 : ∀ᵐ x ∂Q, |x| ≤ D := by
    let A : Set ℝ := {x | ¬ |x| ≤ D}
    have hA : MeasurableSet A := (measurableSet_le continuous_abs.measurable measurable_const).compl
    change Q A = 0
    have hA0 : X A=0 := ae_iff.mp hX0
    have hA1 : Y A=0 := ae_iff.mp hY0
    dsimp only [Q]
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,hA0,hA1,smul_zero,smul_zero,add_zero]
  have hInt (P : Measure ℝ) [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, |x| ≤ D) (n : ℕ) :
      Integrable (fun x : ℝ => x^n) P := by
    refine (integrable_const (μ := P) (D^n)).mono' (by fun_prop) ?_
    filter_upwards [hP] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hMix (n : ℕ) : (∫ x, x^n ∂Q) =
        p*(∫ x, x^n ∂X)+q*(∫ x, x^n ∂Y) := by
    dsimp only [Q]
    rw [integral_add_measure ((hInt Y hY0 n).smul_measure ENNReal.ofReal_ne_top)
      ((hInt X hX0 n).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),ENNReal.toReal_ofReal hp.le]
    simp only [smul_eq_mul,hqp,add_comm]
  obtain ⟨ha1,ha2,ha3⟩ := hShift a
  obtain ⟨hb1,hb2,hb3⟩ := hShift (-b)
  rw [hL'] at ha2 ha3 hb2 hb3
  refine ⟨Q,hQ,⟨D,hD,hQ0⟩,?_,?_,?_,?_⟩
  · have hh := hMix 1
    change (∫ x, x ∂X) = a at ha1
    change (∫ x, x ∂Y) = -b at hb1
    simp only [pow_one] at hh
    rw [ha1,hb1] at hh
    exact hh.trans hm
  · rw [hMix 2,ha2,hb2]
    exact hv'
  · rw [hMix 3,ha3,hb3]
    exact hw'
  intro η hη
  obtain ⟨q',hq'0,hq'1,hq'⟩ := hUGap η hη
  refine ⟨q',hq'0,hq'1,?_⟩
  intro θ hθ
  have hNorm (c : ℝ) : ‖charFun (U.map (fun x : ℝ => c+x)) θ‖ ≤ q' := by
    rw [realCharacteristicOfTranslationV1,norm_mul]
    rw [show ‖Complex.exp ((θ:ℂ)*(c:ℂ)*Complex.I)‖ = 1 from by simp [Complex.norm_exp],one_mul]
    exact hq' θ hθ
  rw [hQchar]
  calc
    _ ≤ ‖((1-p:ℝ):ℂ)*charFun Y θ‖+‖(p:ℂ)*charFun X θ‖ := norm_add_le _ _
    _ = (1-p)*‖charFun Y θ‖+p*‖charFun X θ‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hp1),Real.norm_of_nonneg hp.le]
    _ ≤ (1-p)*q'+p*q' := add_le_add (mul_le_mul_of_nonneg_left (hNorm (-b)) (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left (hNorm a) hp.le)
    _ = _ := by ring
