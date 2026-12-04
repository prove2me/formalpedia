-- Prove2me | solution 1 for unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:57:15.222543+00:00
-- url     : https://prove2.me/submissions/7abfb43c-865f-4c75-869d-7c161038cb18

import Mathlib
import Theorems.hex_1a.hex_81.Thm_Kyprianou_Ch03_submultiplicativeMomentsIffLargeJumpIntegral
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
import Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
import Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch01 Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (n : ℕ) (hn : 0 < n)
    (hBig : (∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂Pi) < ⊤) :
    Integrable (fun w => (runningMaximum X 1 w)^n) P := by
  have realLevyPositiveMarginalPowerMomentFromLargePositiveJumpsV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
      (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
      (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
      (n : ℕ) (hBig : (∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂Pi) < ⊤)
      (t : NNReal) (ht : 0 < t) :
      Integrable (fun w => (max 0 (X t w)) ^ n) P := by
    obtain ⟨T,_,_,hPi,hCF⟩ := Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 Pi hX.1 hT
    let Y : NNReal → Omega → ℝ := fun s w => if s = 0 then 0 else X s w
    have hy : ProbabilityTheory.IsLevyProcess Y P := Kyprianou.Ch06.realLevyComponentsToPublished
      P X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2
    have hYeq := Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hX.2.1
    have hYcf (s : NNReal) (xi : ℝ) :
        charFun (P.map (Y s)) xi = Complex.exp (((s:ℝ):ℂ) * levyTripleExponent T xi) := by
      have hEq : Y s =ᵐ[P] X s := hYeq.mono (fun _ hw => hw s)
      rw [Measure.map_congr hEq]
      exact hCF s xi
    let G (x : ℝ) := (1 + max 0 x) ^ n
    have hg0 (x : ℝ) : 0 ≤ G x := by dsimp [G]; positivity
    have hgM : Measurable G := by dsimp only [G]; fun_prop
    have hg : Kyprianou.Ch03.IsSubmultiplicative G := by
      refine ⟨hg0,1,zero_lt_one,?_⟩
      intro x y
      rw [one_mul]
      change (1+max 0 (x+y))^n ≤ (1+max 0 x)^n * (1+max 0 y)^n
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hs : max 0 (x+y) ≤ max 0 x + max 0 y :=
        max_le (by positivity) (add_le_add (le_max_right _ _) (le_max_right _ _))
      nlinarith [mul_nonneg (le_max_left 0 x) (le_max_left 0 y)]
    have hgBound (R : ℝ) (hR : 0 ≤ R) :
        ∃ M : ℝ, ∀ x : ℝ, |x| ≤ R → G x ≤ M := by
      refine ⟨(1+R)^n,fun x hx => ?_⟩
      have hm : max 0 x ≤ R := max_le hR ((le_abs_self x).trans hx)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    let S : Set ℝ := {x | 1 ≤ |x|}
    have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
    have hInt : IntegrableOn G S T.levyMeasure := by
      rw [hPi]
      refine ⟨hgM.aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      let C : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^n)
      let f : ℝ → ℝ≥0∞ := (Ioi (1:ℝ)).indicator (fun x => ENNReal.ofReal (x^n))
      have hf : Measurable f := ((measurable_id.pow_const n).ennreal_ofReal).indicator measurableSet_Ioi
      have hLe (x : ℝ) : ‖G x‖ₑ ≤ C + C * f x := by
        rw [Real.enorm_eq_ofReal (hg0 x)]
        by_cases hx : 1 < x
        · have hx0 : 0 ≤ x := zero_le_one.trans hx.le
          have hfEq : f x = ENNReal.ofReal (x^n) := indicator_of_mem hx _
          rw [hfEq,show C = ENNReal.ofReal ((2:ℝ)^n) from rfl,← ENNReal.ofReal_mul (by positivity),← mul_pow]
          have he : ENNReal.ofReal (G x) ≤ ENNReal.ofReal ((2*x)^n) := by
            dsimp only [G]; rw [max_eq_right hx0]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) _)
          exact he.trans (le_add_left le_rfl)
        · have hfx : f x = 0 := indicator_of_notMem hx _
          rw [hfx,mul_zero,add_zero]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
            (by linarith [max_le (zero_le_one : (0:ℝ)≤1) (le_of_not_gt hx)]) _)
      have hSfin : Pi S < ⊤ := by
        have hBd (x : ℝ) : S.indicator (fun _ => (1:ℝ≥0∞)) x ≤ ENNReal.ofReal (min 1 (x^2)) := by
          by_cases hx : x ∈ S
          · have hx' : 1 ≤ |x| := hx
            have hh : 1 ≤ x^2 := by simpa only [sq_abs] using (one_le_pow₀ (n := 2) hx')
            simp [hx,min_eq_left hh]
          · simp [hx]
        have hh := lintegral_mono (μ := Pi) hBd
        rw [lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply_univ] at hh
        exact hh.trans_lt hT.2.1
      have hf_fin : (∫⁻ x, f x ∂Pi.restrict S) < ⊤ := by
        apply (lintegral_mono' Measure.restrict_le_self (f := f) (g := f) le_rfl).trans_lt
        simpa only [f,lintegral_indicator measurableSet_Ioi] using hBig
      apply (lintegral_mono hLe).trans_lt
      rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,lintegral_const_mul _ hf]
      apply ENNReal.add_lt_top.mpr
      exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSfin,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin⟩
    have hi := (Kyprianou.Ch03.submultiplicativeMomentsIffLargeJumpIntegral P Y hy
        T hYcf G hg hgM hgBound).mp hInt t ht
    have hi' : Integrable (fun w => G (X t w)) P := by simpa [Y,ht.ne'] using hi
    apply hi'.mono'
    · exact ((measurable_const.max (hX.1 t)).pow_const n).aestronglyMeasurable
    · exact Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (pow_nonneg (le_max_left (0:ℝ) _) _)]
        apply pow_le_pow_left₀ (le_max_left (0:ℝ) _)
        have hh := max_le (abs_nonneg (X t w)) (le_abs_self (X t w))
        linarith

  have powerIntegrableOfAffineHalfTailBoundV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
      (M Z : Omega → ℝ) (hM : AEMeasurable M P) (hZ : AEMeasurable Z P)
      (hM0 : 0 ≤ᵐ[P] M) (hZ0 : 0 ≤ᵐ[P] Z)
      (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 0 < n)
      (hi : Integrable (fun w => Z w ^ n) P)
      (hTail : ∀ a : ℝ, K ≤ a → P {w | 2*a < M w} * (1/2 : ENNReal) ≤ P {w | a < Z w}) :
      Integrable (fun w => M w ^ n) P := by
    let Y (w : Omega) := M w ^ n
    let V (w : Omega) := (2*(K+Z w))^n
    have hYM : AEMeasurable Y P := hM.pow_const n
    have hVM : AEMeasurable V P := ((aemeasurable_const.add hZ).const_mul _).pow_const n
    have hi' : Integrable V P := by
      have h := ((integrable_const (K^n)).add hi).const_mul ((4:ℝ)^n)
      apply h.mono' hVM.aestronglyMeasurable
      filter_upwards [hZ0] with w hw
      change 0 ≤ Z w at hw
      have hV0 : 0 ≤ V w := by dsimp [V]; positivity
      rw [Real.norm_of_nonneg hV0]
      have hn0 : 0 ≤ max K (Z w) := hK.trans (le_max_left _ _)
      have hbound : 2*(K+Z w) ≤ 4*max K (Z w) := by linarith [le_max_left K (Z w),le_max_right K (Z w)]
      refine (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(K+Z w)) hbound n).trans ?_
      rw [mul_pow]
      gcongr
      by_cases h : Z w ≤ K
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg hw _)
      · rw [max_eq_right (le_of_not_ge h)]
        exact le_add_of_nonneg_left (pow_nonneg hK _)
    apply Kyprianou.Ch07.Bridges.integrableOfHalfTailBound P Y V hYM
      (hM0.mono fun _ hw => pow_nonneg hw _) (hZ0.mono fun w hw => by change 0 ≤ Z w at hw; dsimp [V]; positivity) hi'
    intro t ht
    let r : ℝ := t ^ (1/(n:ℝ))
    have hr : 0 < r := Real.rpow_pos_of_pos ht _
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hpow : r^n = t := by
      dsimp [r]
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,one_div_mul_cancel hnr,Real.rpow_one]
    have hYeq : P {w | t < Y w} = P {w | r < M w} := by
      apply measure_congr
      filter_upwards [hM0] with w hw
      apply propext
      change t < M w^n ↔ r < M w
      rw [← hpow]
      exact pow_lt_pow_iff_left₀ hr.le hw hn.ne'
    have hVeq : P {w | t < V w} = P {w | r < 2*(K+Z w)} := by
      apply measure_congr
      filter_upwards [hZ0] with w hw
      change 0 ≤ Z w at hw
      apply propext
      change t < (2*(K+Z w))^n ↔ r < 2*(K+Z w)
      rw [← hpow]
      exact pow_lt_pow_iff_left₀ hr.le (by positivity) hn.ne'
    rw [hYeq,hVeq]
    by_cases ha : K ≤ r/2
    · have h := hTail (r/2) ha
      rw [show 2*(r/2) = r by ring] at h
      exact h.trans (measure_mono (fun w hw => by
        change r/2 < Z w at hw
        change r < 2*(K+Z w)
        linarith))
    · have hfull : P {w | r < 2*(K+Z w)} = 1 := by
        rw [← measure_univ (μ := P)]
        apply measure_congr
        filter_upwards [hZ0] with w hw
        change 0 ≤ Z w at hw
        have he : r < 2*(K+Z w) := by linarith [lt_of_not_ge ha]
        exact propext (show (r < 2*(K+Z w)) ↔ True from iff_true_intro he)
      rw [hfull]
      calc
        _ ≤ P {w | r < M w} * 1 := by gcongr; norm_num
        _ ≤ 1 := by simpa only [mul_one] using (show P {w | r < M w} ≤ 1 from by rw [← measure_univ (μ := P)]; exact measure_mono (subset_univ _))

  have realLevyUnitSupremumPositivePowerMomentV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
      (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
      (n : ℕ) (hn : 0 < n) (hInt : Integrable (fun w => (max 0 (X 1 w))^n) P) :
      Integrable (fun w => (runningMaximum X 1 w)^n) P := by
    let M := runningMaximum X 1
    let Z (w : Omega) := max 0 (X 1 w)
    have hM : AEMeasurable M P := by
      exact Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
        (fun _ => 1) aemeasurable_const
    have hZ : AEMeasurable Z P := (measurable_const.max (hX.1 1)).aemeasurable
    obtain ⟨K,hK,hGood⟩ := Kyprianou.Ch07.Bridges.unitResidualUniformHalf P X hX
    let samples : ℕ → NNReal
      | 0 => 0
      | 1 => 1
      | i+2 => TopologicalSpace.denseSeq NNReal i
    have hd : Dense (range samples) := by
      apply (TopologicalSpace.denseRange_denseSeq NNReal).mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i+2,rfl⟩
    have h0 : (0 : NNReal) ∈ range samples := ⟨0,rfl⟩
    have h1 : (1 : NNReal) ∈ range samples := ⟨1,rfl⟩
    have hBounds : ∀ᵐ w ∂P, BddAbove (range (fun t : Icc (0:NNReal) 1 => X t.1 w)) := by
      filter_upwards [hX.2.2.2.2] with w hw
      exact AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hw u).1) (fun u => by
          rcases (hw u).2 with h | h
          · subst u; exact ⟨X 0 w,by simp⟩
          · exact h) 1
    have hSet (w : Omega) : (fun u => X u w) '' Icc (0:NNReal) 1 =
        range (fun t : Icc (0:NNReal) 1 => X t.1 w) := by ext y; simp
    have hM0 : 0 ≤ᵐ[P] M := by
      filter_upwards [hX.2.1,hBounds] with w hw hb
      change 0 ≤ sSup ((fun u => X u w) '' Icc (0:NNReal) 1)
      rw [hSet w,← hw]
      exact le_csSup hb ⟨⟨0,⟨le_rfl,zero_le⟩⟩,rfl⟩
    apply powerIntegrableOfAffineHalfTailBoundV1 P M Z hM hZ hM0
      (Eventually.of_forall fun _ => le_max_left _ _) K hK n hn hInt
    intro a ha
    let g (x : ℝ) := max 0 x
    have hg : Measurable g := measurable_const.max measurable_id
    have hl (x y : ℝ) : g x ≤ g y + |y-x| := by
      change max 0 x ≤ max 0 y + |y-x|
      apply max_le (by positivity)
      linarith [le_max_right (0:ℝ) y,neg_abs_le (y-x)]
    have hh := Kyprianou.Ch07.Bridges.countableGridLipschitzMaximalTail P X hX g hg hl samples a (hGood a ha)
    have hmeasure :
        P {w | 2*a < M w} ≤ P {w | ∃ i : ℕ, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)} := by
      apply measure_mono_ae
      filter_upwards [hX.2.1,hX.2.2.2.2,hBounds] with w hz hr hb
      intro hlt
      change 2*a < M w at hlt
      change ∃ i : ℕ, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)
      by_contra! h
      have hs : (⨆ i : ℕ, if samples i ≤ 1 then ENNReal.ofReal (X (samples i) w) else 0)
          ≤ ENNReal.ofReal (2*a) := by
        apply iSup_le
        intro i
        split_ifs with hi
        · exact ENNReal.ofReal_le_ofReal ((le_max_right (0:ℝ) _).trans (h i hi))
        · exact bot_le
      have hrep := AvramDividend.Classical.avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
        (fun u => X u w) (fun u => (hr u).1) hz samples hd h0 1 h1 hb
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*a),hrep] at h'
      have hlt' : 2*a < ⨆ t : Icc (0:NNReal) 1, X t.1 w := by
        simpa only [M,runningMaximum,hSet,iSup] using hlt
      exact (not_lt_of_ge h') hlt'
    exact (show P {w | 2*a < M w} * (1/2 : ENNReal) ≤ _ from by gcongr).trans hh
  have hp := realLevyPositiveMarginalPowerMomentFromLargePositiveJumpsV1
    P X b sigma2 Pi hX hT n hBig 1 zero_lt_one
  exact realLevyUnitSupremumPositivePowerMomentV1 P X hX n hn hp
