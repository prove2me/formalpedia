-- Prove2me | solution 1 for syntheticKilledHeightPotentialFamilyForTripletV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:57:55.730685+00:00
-- url     : https://prove2.me/submissions/4b511d37-1278-4d59-86a6-c7a30ca1cbea

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_52.hex_c8.Thm_ProbabilityTheory_levyCompensatedIntegrand_def
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.AbsMax
import Theorems.hex_cd.hex_49.Thm_Kyprianou_Ch02_nonnegativeLawComplexLaplaceAnalyticV1
import Theorems.hex_b7.hex_6d.Thm_Kyprianou_Ch02_subordinatorComplexLaplaceImaginaryBoundaryV1
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_8e.hex_b5.Thm_canonicalPureJumpPhysicalCountsOnBoundedWindowV1
import Theorems.hex_e4.hex_43.Thm_Kyprianou_subordinatorCriterionCh02V3
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_14.hex_1c.Thm_Kyprianou_Ch04_exercise46ExponentialDensityLaplaceV1
import Theorems.hex_b6.hex_c0.Thm_Kyprianou_Ch05_killedSubordinatorProductLifetimeV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem sigmaFiniteOfLevySquareIntegrabilityV1
    (ν : Measure ℝ) (hZero : ν {0} = 0)
    (hInt : (∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂ν) < ⊤) : SigmaFinite ν := by
  classical
  let E (n : ℕ) := {z : ℝ | 1 / ((n : ℝ) + 1) ≤ z ^ 2}
  let S (n : ℕ) := ({0} : Set ℝ) ∪ E n
  have hE (n : ℕ) : ν (E n) < ⊤ := by
    let c : ℝ := 1 / ((n : ℝ) + 1)
    have hc : 0 < c := by positivity
    have hc1 : c ≤ 1 := by
      dsimp [c]
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hm : MeasurableSet (E n) := measurableSet_le measurable_const (continuous_pow 2).measurable
    have hb : ENNReal.ofReal c * ν (E n) ≤
        ∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂ν := by
      calc
        _ = ∫⁻ z, (E n).indicator (fun _ => ENNReal.ofReal c) z ∂ν := by
          rw [lintegral_indicator hm, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ E n
          · rw [Set.indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (le_min hc1 hz)
          · simp [Set.indicator_of_notMem hz]
    by_contra! hf
    rw [top_unique hf, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))] at hb
    exact (not_le_of_gt hInt) hb
  apply Measure.sigmaFinite_of_countable (S := Set.range S) (Set.countable_range S)
  · rintro B ⟨n,rfl⟩
    calc
      ν (S n) ≤ ν {0} + ν (E n) := measure_union_le _ _
      _ < ⊤ := by simpa [hZero] using hE n
  · ext z
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    by_cases h : z = 0
    · exact ⟨S 0, ⟨0,rfl⟩, Or.inl (Set.mem_singleton_iff.mpr h)⟩
    · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sq_pos_of_ne_zero h)
      exact ⟨S n, ⟨n,rfl⟩, Or.inr hn.le⟩

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem killedHeightTripletPositiveLevyControlV1
    (eta d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet eta d ν φ) :
    IsLevyMeasure ν ∧ Integrable (fun z : ℝ => min 1 |z|) (ν.restrict (Ioi 0)) ∧
      ν.restrict (Ioi 0) = ν := by
  obtain ⟨hEta,hD,hSupp,hFinite,hPhi⟩ := hT
  have hv : ∀ᵐ z ∂ν, 0 < z := ae_iff.mpr (by simp only [not_lt]; exact hSupp)
  have hVr : ν.restrict (Ioi (0 : ℝ)) = ν :=
    Measure.restrict_eq_self_of_ae_mem hv
  have hp : ∀ᵐ z ∂(ν.restrict (Ioi (0 : ℝ))), 0 < z := ae_restrict_mem measurableSet_Ioi
  refine ⟨⟨?_,?_⟩,?_,hVr⟩
  · exact measure_mono_null (by simp) hSupp
  · rw [← hVr]
    exact lt_of_le_of_lt (lintegral_mono_ae (hp.mono (fun z hz => by
      apply ENNReal.ofReal_le_ofReal
      by_cases h : z ≤ 1
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr h)])
      · rw [min_eq_left (le_of_not_ge h)]; exact min_le_left _ _))) hFinite
  · refine ⟨(measurable_const.min continuous_abs.measurable).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono_ae (hp.mono (fun z hz => ?_))) hFinite
    rw [abs_of_pos hz, Real.norm_of_nonneg (le_min zero_le_one hz.le)]

private theorem uncompensatedExponentOfPositiveFiniteVariationTripletV1
    (ν : Measure ℝ) (d : ℝ)
    (hν : IsLevyMeasure ν)
    (hInt : Integrable (fun z : ℝ => min 1 |z|) (ν.restrict (Ioi 0)))
    (hSupp : ν.restrict (Ioi (0 : ℝ)) = ν)
    (ξ : ℝ) :
    let c := ∫ x in Ioo (0 : ℝ) 1, x ∂ν
    Kyprianou.Ch01.levyTripleExponent ⟨d+c,0,ν,hν⟩ ξ =
      Complex.I * ((d * ξ : ℝ) : ℂ) +
        ∫ x in Ioi (0 : ℝ), (Complex.exp (Complex.I * ((ξ*x : ℝ) : ℂ)) - 1) ∂ν := by
  classical
  dsimp only
  let B : Set ℝ := Ioo 0 1
  let c := ∫ x in B, x ∂ν
  let J (x : ℝ) : ℂ := (Complex.I * (ξ : ℂ)) * (B.indicator (fun x : ℝ => (x : ℂ)) x)
  have hB : MeasurableSet B := measurableSet_Ioo
  have hSmall : IntegrableOn (fun x : ℝ => x) B ν := by
    have hm : ν.restrict B ≤ ν.restrict (Ioi (0 : ℝ)) :=
      Measure.restrict_mono_set _ (fun _ h => h.1)
    have hi := hInt.mono_measure hm
    apply hi.mono' measurable_id.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := ν) hB] with x hx
    change ‖x‖ ≤ min 1 |x|
    rw [Real.norm_eq_abs, abs_of_pos hx.1, min_eq_right hx.2.le]
  have hSmallC : IntegrableOn (fun x : ℝ => (x : ℂ)) B ν := hSmall.ofReal
  have hJ : Integrable J ν := ((integrable_indicator_iff hB).mpr hSmallC).const_mul _
  have hνpos : ∀ᵐ x ∂ν, 0 < x := by
    rw [← hSupp]
    exact ae_restrict_mem measurableSet_Ioi
  have hComp : Integrable (levyCompensatedIntegrand ξ) ν := integrable_levyCompensatedIntegrand hν ξ
  have hEq : (fun x => levyCompensatedIntegrand ξ x + J x) =ᵐ[ν]
      (fun x => Complex.exp (Complex.I * ((ξ*x : ℝ) : ℂ)) - 1) := by
    filter_upwards [hνpos] with x hx
    unfold levyCompensatedIntegrand J
    rw [abs_of_pos hx]
    by_cases hl : x < 1
    · simp [B,hx,hl]
      push_cast
      ring
    · simp [B,hx,hl]
      push_cast
      ring
  have he : (∫ x, Complex.exp (Complex.I * ((ξ*x : ℝ) : ℂ)) - 1 ∂ν) =
      (∫ x, levyCompensatedIntegrand ξ x ∂ν) + ∫ x, J x ∂ν := by
    rw [← integral_congr_ae hEq, integral_add hComp hJ]
  have hJI : (∫ x, J x ∂ν) = Complex.I * (ξ : ℂ) * (c : ℂ) := by
    unfold J c
    rw [integral_const_mul, integral_indicator hB]; congr 1; exact Complex.ofRealCLM.integral_comp_comm hSmall
  change Kyprianou.Ch01.levyTripleExponent ⟨d+c,0,ν,hν⟩ ξ = _
  unfold Kyprianou.Ch01.levyTripleExponent
  rw [hSupp, he, hJI]
  simp
  push_cast
  ring

open Set Filter Metric Topology Bornology
open scoped Topology
set_option autoImplicit false

private theorem boundedHolomorphicRightHalfPlaneUniquenessFromImaginaryAxisV1
    (f : ℂ → ℂ)
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.re})
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C)
    (hB : ∀ z : ℂ, z.re = 0 → f z = 0) :
    ∀ z : ℂ, 0 ≤ z.re → f z = 0 := by
  intro z hz
  by_cases h0 : z.re = 0
  · exact hB z h0
  by_contra hn
  have hz' : 0 < z.re := lt_of_le_of_ne hz (Ne.symm h0)
  let g (w : ℂ) := f w / (1+w)
  have hDenNe (w : ℂ) (hw : 0 ≤ w.re) : (1:ℂ) + w ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hg : 0 < ‖g z‖ := norm_pos_iff.mpr (div_ne_zero hn (hDenNe z hz))
  let R : ℝ := max (‖z‖+1) (2 + C/‖g z‖)
  have hR : ‖z‖ < R := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hR' : 0 < R-1 := by
    have h := le_max_right (‖z‖+1) (2+C/‖g z‖)
    change 2+C/‖g z‖ ≤ R at h
    linarith [div_nonneg hC hg.le]
  let U : Set ℂ := {w : ℂ | 0 < w.re} ∩ ball 0 R
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hUclose : closure U ⊆ {w : ℂ | 0 ≤ w.re} ∩ closedBall 0 R :=
    closure_minimal (fun w hw => ⟨(show 0 ≤ w.re from le_of_lt (show 0 < w.re from hw.1)),ball_subset_closedBall hw.2⟩)
      ((isClosed_le continuous_const Complex.continuous_re).inter isClosed_closedBall)
  have hFu := hf.mono (show U ⊆ {w : ℂ | 0 < w.re} from inter_subset_left)
  have hDen : Differentiable ℂ (fun w : ℂ => 1+w) := by fun_prop
  have hGu : DiffContOnCl ℂ g U := by
    refine ⟨?_,?_⟩
    · exact hFu.differentiableOn.div hDen.differentiableOn
        (fun w hw => hDenNe w hw.1.le)
    · exact hFu.continuousOn.div hDen.continuous.continuousOn
        (fun w hw => hDenNe w (hUclose hw).1)
  have hOn (w : ℂ) (hw : w ∈ frontier U) : ‖g w‖ ≤ C/(R-1) := by
    have hwc : w ∈ closure U := frontier_subset_closure hw
    have hwre : 0 ≤ w.re := (hUclose hwc).1
    by_cases hwr : w.re = 0
    · simp [g,hB w hwr, div_nonneg hC hR'.le]
    · have hwpos : 0 < w.re := lt_of_le_of_ne hwre (Ne.symm hwr)
      have hwR : R ≤ ‖w‖ := by
        by_contra! hh
        have hmem : w ∈ U := ⟨hwpos, by simpa [Metric.mem_ball, dist_zero_right] using hh⟩
        exact hw.2 (hUo.interior_eq.symm ▸ hmem)
      have hDenLower : R-1 ≤ ‖(1:ℂ)+w‖ := by
        have hh := norm_sub_le ((1:ℂ)+w) (1:ℂ)
        rw [show ((1:ℂ)+w)-1 = w by ring,norm_one] at hh
        linarith
      calc
        _ = ‖f w‖ / ‖(1:ℂ)+w‖ := norm_div _ _
        _ ≤ C / ‖(1:ℂ)+w‖ := div_le_div_of_nonneg_right (hBound w hwre) (norm_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left hC hR' hDenLower
  have hzU : z ∈ U := ⟨hz', by simpa [Metric.mem_ball, dist_zero_right] using hR⟩
  have hzbd := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_ball : IsBounded (ball (0:ℂ) R)).subset inter_subset_right) hGu hOn (subset_closure hzU)
  have hHi : C/(R-1) < ‖g z‖ := by
    have h2 : 2 + C/‖g z‖ ≤ R := le_max_right _ _
    have h3 : C / ‖g z‖ < R-1 := by linarith
    have h4 := (div_lt_iff₀ hg).mp h3
    exact (div_lt_iff₀ hR').mpr (by simpa only [mul_comm] using h4)
  exact (not_le_of_gt hHi) hzbd

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem nonnegativeLevyMarginalComplexLaplaceFromCharacteristicV1
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (ν : Measure ℝ) (d : ℝ) (t : NNReal)
    (hQ : Q (Iio 0) = 0)
    (hint : Integrable (fun x : ℝ => min (1 : ℝ) |x|) (ν.restrict (Ioi 0)))
    (hd : 0 ≤ d)
    (hChar : ∀ ξ : ℝ, charFun Q ξ =
      Complex.exp ((((t : ℝ) : ℂ)) *
        (Complex.I * ((d * ξ : ℝ) : ℂ) +
          ∫ x in Ioi (0 : ℝ),
            (Complex.exp (Complex.I * (((ξ * x : ℝ) : ℂ))) - 1) ∂ν))) :
    ∀ z : ℂ, 0 ≤ z.re →
      (∫ x, Complex.exp (-z * (x : ℂ)) ∂Q) =
        Complex.exp (-(((t : ℝ) : ℂ)) *
          ((d : ℂ) * z + ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-z * (x : ℂ))) ∂ν)) := by
  let Ξ : ℂ → ℂ := fun z => (d : ℂ) * z + ∫ x in Ioi (0 : ℝ),
    (1 - Complex.exp (-z * (x : ℂ))) ∂ν
  let F : ℂ → ℂ := fun z => ∫ x, Complex.exp (-z * (x : ℂ)) ∂Q
  let G : ℂ → ℂ := fun z => Complex.exp (-(((t : ℝ) : ℂ)) * Ξ z)
  have hF := Kyprianou.Ch02.nonnegativeLawComplexLaplaceAnalyticV1 Q hQ
  have hG := Kyprianou.Ch02.subordinatorExponentComplexLaplaceAnalyticV1 ν hint d hd t
  have hBoundary := Kyprianou.Ch02.subordinatorComplexLaplaceImaginaryBoundaryV1 Q ν d t hChar
  have hS : DiffContOnCl ℂ (F-G) {z : ℂ | 0 < z.re} := hF.1.sub hG.1
  have hNorm (z : ℂ) (hz : 0 ≤ z.re) : ‖(F-G) z‖ ≤ 2 := by
    exact (norm_sub_le (F z) (G z)).trans (by
      have h1 : ‖F z‖ ≤ 1 := hF.2 z hz
      have h2 : ‖G z‖ ≤ 1 := hG.2 z hz
      linarith)
  have hAxis (z : ℂ) (hz : z.re = 0) : (F-G) z = 0 := by
    have he : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hz]
    change F z - G z = 0
    rw [he]
    exact sub_eq_zero.mpr (hBoundary z.im)
  intro z hz
  exact sub_eq_zero.mp (boundedHolomorphicRightHalfPlaneUniquenessFromImaginaryAxisV1
    (F-G) hS 2 (by norm_num) hNorm hAxis z hz)

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem unkilledSubordinatorWithPrescribedKilledHeightTripletExistsV1
    (eta d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet eta d ν φ) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hp : IsProbabilityMeasure P), letI : IsProbabilityMeasure P := hp
        ∃ Y : NNReal → Ω → ℝ, Kyprianou.Ch03.IsSubordinator P Y ∧
          (∀ t, AEMeasurable (Y t) P) ∧
          ∀ (t : NNReal) (β : ℝ), 0 ≤ β →
            (∫ w, Real.exp (-β * Y t w) ∂P) = Real.exp (-(t : ℝ)*(φ β-eta)) := by
  obtain ⟨hν,hInt,hSupp⟩ := killedHeightTripletPositiveLevyControlV1 eta d ν φ hT
  obtain ⟨hEta,hD,hSupp0,hFinite,hPhi⟩ := hT
  let c := ∫ x in Ioo (0 : ℝ) 1, x ∂ν
  letI : SigmaFinite ν := sigmaFiniteOfLevySquareIntegrabilityV1 ν hν.1 hν.2
  obtain ⟨Ω,m,P,hP,N,Y,hY,hChar,hTail⟩ :=
    canonicalPureJumpPhysicalCountsOnBoundedWindowV1 (d+c) ν hν 1
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hP
  have hYm (t : NNReal) : AEMeasurable (Y t) P  := by
    by_contra hn
    have h := hChar t 0
    rw [Measure.map_of_not_aemeasurable hn] at h
    apply (Complex.exp_ne_zero _)
    exact h.symm.trans (by simp [charFun])
  have hChar' (t : NNReal) (ξ : ℝ) : charFun (P.map (Y t)) ξ =
      Complex.exp ((((t : ℝ) : ℂ)) *
        Kyprianou.Ch01.levyTripleExponent ⟨-(-(d+c)), (0 : NNReal)^2, ν, hν⟩ ξ) := by
    simpa using hChar t ξ
  have hMon := (Kyprianou.subordinatorCriterionCh02V3 (-(d+c)) 0 ν hν P Y hY hChar').mpr
    ⟨measure_mono_null (Iio_subset_Iic_self) hSupp0,rfl,hInt,by change 0 ≤ -(-(d+c))-c; linarith⟩
  refine ⟨Ω,m,P,hP,Y,⟨hY,hMon⟩,hYm,?_⟩
  intro t β hβ
  let Q := P.map (Y t)
  letI : IsProbabilityMeasure Q := ⟨by
    change P.map (Y t) univ = 1
    rw [Measure.map_apply_of_aemeasurable (hYm t) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hQ : Q (Iio (0 : ℝ)) = 0 := by
    change P.map (Y t) (Iio (0 : ℝ)) = 0
    rw [Measure.map_apply_of_aemeasurable (hYm t) measurableSet_Iio]
    have h0 : Y 0 = fun _ => 0 := hY.start_zero
    have hh : ∀ᵐ w ∂P, ¬ Y t w < 0 := by
      filter_upwards [hMon] with w hm
      have h := hm (show (0 : NNReal) ≤ t by exact zero_le)
      change Y 0 w ≤ Y t w at h
      rw [h0] at h
      exact not_lt_of_ge h
    change P {w | Y t w < 0} = 0
    simpa only [not_not] using ae_iff.mp hh
  have hChar0 (ξ : ℝ) := hChar t ξ
  have hUn (ξ : ℝ) : charFun Q ξ =
      Complex.exp ((((t : ℝ) : ℂ)) *
        (Complex.I * ((d * ξ : ℝ) : ℂ) +
          ∫ x in Ioi (0 : ℝ), (Complex.exp (Complex.I * ((ξ*x : ℝ) : ℂ)) - 1) ∂ν)) := by
    rw [hChar0, uncompensatedExponentOfPositiveFiniteVariationTripletV1 ν d hν hInt hSupp ξ]
  have hLc := nonnegativeLevyMarginalComplexLaplaceFromCharacteristicV1 Q ν d t hQ hInt hD
    hUn (β : ℂ) (by simpa)
  have hYCast : ((∫ w, Real.exp (-β*Y t w) ∂P : ℝ) : ℂ) =
      ∫ z, Complex.exp (-(β : ℂ) * (z : ℂ)) ∂Q := by
    rw [← integral_complex_ofReal]
    change _ = ∫ z, Complex.exp (-(β : ℂ) * (z : ℂ)) ∂(P.map (Y t))
    rw [integral_map (hYm t) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with w
    push_cast
    rfl
  have hPCast : ((φ β - eta : ℝ) : ℂ) =
      (d : ℂ) * (β : ℂ) +
        ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-(β : ℂ) * (x : ℂ))) ∂ν := by
    rw [show φ β-eta = d*β + ∫ x in Ioi (0 : ℝ), (1-Real.exp (-β*x)) ∂ν by rw [hPhi β hβ]; ring]
    push_cast
    rw [← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp]
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [hYCast,Complex.ofReal_exp,hLc]
  push_cast
  push_cast at hPCast
  rw [hPCast]
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem exponentialLifetimeOnExtendedNonnegativeTimeV1
    (c : ℝ) (hc : 0 < c) :
    ∃ Q : Measure (WithTop NNReal), IsProbabilityMeasure Q ∧
      ∀ t : NNReal, Q (Ioi (t : WithTop NNReal)) = ENNReal.ofReal (Real.exp (-c*(t:ℝ))) := by
  let g (t : ℝ) := ENNReal.ofReal (c * Real.exp (-c*t))
  let Q0 := ((volume : Measure ℝ).restrict (Ioi 0)).withDensity g
  have hQ : IsProbabilityMeasure Q0 := by
    constructor
    have h := Kyprianou.Ch04.exercise46ExponentialDensityLaplaceV1 c c 0 hc.le hc le_rfl
    simpa [Q0,g,ne_of_gt hc] using h
  let f : ℝ → WithTop NNReal := fun t => (t.toNNReal : WithTop NNReal)
  have hf : Measurable f := WithTop.continuous_coe.measurable.comp continuous_real_toNNReal.measurable
  refine ⟨Q0.map f,⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ]; exact hQ.measure_univ⟩,?_⟩
  intro t
  have hs : f ⁻¹' Ioi (t : WithTop NNReal) = Ioi (t : ℝ) := by
    ext r
    change ((t : WithTop NNReal) < (r.toNNReal : WithTop NNReal)) ↔ (t : ℝ) < r
    rw [WithTop.coe_lt_coe]
    by_cases hr : 0 ≤ r
    · simpa only [Real.coe_toNNReal _ hr] using
        (show t < r.toNNReal ↔ (t:ℝ) < (r.toNNReal:ℝ) from Iff.rfl)
    · rw [Real.toNNReal_of_nonpos (le_of_not_ge hr)]
      exact iff_of_false (not_lt_of_ge zero_le) (not_lt_of_ge ((le_of_not_ge hr).trans t.coe_nonneg))
  rw [Measure.map_apply hf measurableSet_Ioi, hs,
    show Q0 = _ from rfl,withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi t.coe_nonneg)]
  have he : g = fun s => ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-c*s)) := by
    funext x
    exact ENNReal.ofReal_mul hc.le
  rw [he,lintegral_const_mul _ (by fun_prop),
    AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi c (t : ℝ) hc, ← ENNReal.ofReal_mul hc.le]
  congr 1
  field_simp [hc.ne']

private theorem unkilledSubordinatorHasInfiniteLifetimeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (hY : Kyprianou.Ch03.IsSubordinator P Y) :
    Kyprianou.Ch05.IsKilledSubordinator P Y (fun _ => (⊤ : WithTop NNReal)) 0 := by
  refine ⟨hY,le_rfl,measurable_const,fun _ _ => rfl,?_,?_⟩
  · intro t
    change P {w : Ω | (t : WithTop NNReal) < ⊤} = _
    rw [show {w : Ω | (t : WithTop NNReal) < ⊤} = univ from Set.eq_univ_of_forall (fun _ => WithTop.coe_lt_top _)]
    simp
  · rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
theorem solution
    (eta d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet eta d ν φ) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hp : IsProbabilityMeasure P), letI : IsProbabilityMeasure P := hp
        ∃ (Y : NNReal → Ω → ℝ) (D : Ω → WithTop NNReal) (U : ℝ → Measure ℝ),
          Kyprianou.Ch05.IsKilledSubordinator P Y D eta ∧
          Kyprianou.Ch05.IsKilledPotentialFamily P Y D U ∧
          (∀ (t : NNReal) (β : ℝ), 0 ≤ β →
            (∫ w, Real.exp (-β * Y t w) ∂P) = Real.exp (-(t : ℝ)*(φ β-eta))) := by
  classical
  obtain ⟨Ω,m,P,hp,Y,hY,hm,hLaw⟩ :=
    unkilledSubordinatorWithPrescribedKilledHeightTripletExistsV1 eta d ν φ hT
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hp
  have hD := unkilledSubordinatorHasInfiniteLifetimeV1 P Y hY
  by_cases he : eta = 0
  · subst eta
    obtain ⟨U,hU⟩ := Kyprianou.Ch05.canonicalKilledPotentialFamilyV1 P Y _ 0 hD
    exact ⟨Ω,m,P,hp,Y,_,U,hD,hU,hLaw⟩
  · have hpeta : 0 < eta := lt_of_le_of_ne hT.1 (Ne.symm he)
    obtain ⟨Q,hQ,hTail⟩ := exponentialLifetimeOnExtendedNonnegativeTimeV1 eta hpeta
    letI : IsProbabilityMeasure Q := hQ
    let Z (t : NNReal) (w : Ω × WithTop NNReal) := Y t w.1
    have hK : Kyprianou.Ch05.IsKilledSubordinator (P.prod Q) Z Prod.snd eta :=
      Kyprianou.Ch05.killedSubordinatorProductLifetimeV1 P Y _ 0 hD Q eta hpeta hTail
    obtain ⟨U,hU⟩ := Kyprianou.Ch05.canonicalKilledPotentialFamilyV1 (P.prod Q) Z Prod.snd eta hK
    refine ⟨Ω × WithTop NNReal,inferInstance,P.prod Q,inferInstance,Z,Prod.snd,U,hK,hU,?_⟩
    intro t β hβ
    let g (u : Ω) := Real.exp (-β * Y t u)
    change (∫ w, g w.1 ∂(P.prod Q)) = _
    rw [integral_fun_fst]
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hLaw t β hβ
