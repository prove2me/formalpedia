-- Prove2me | solution 1 for cappedLevyProcessOneTimeMomentsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:54:37.685386+00:00
-- url     : https://prove2.me/submissions/b9ceefcb-b4ec-4dab-bc4a-74763dd2d616

import Mathlib
import Theorems.hex_1a.hex_81.Thm_Kyprianou_Ch03_submultiplicativeMomentsIffLargeJumpIntegral
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch01 Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (XK : ℝ → NNReal → Omega → ℝ) (Pi : Measure ℝ) (sigma2 : NNReal)
    (PiK : ℝ → Measure ℝ) (bK : ℝ → ℝ) (n : ℕ)
    (hPos : (∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂Pi) < ⊤)
    (hCap : ∀ K : ℝ, 0 < K → ∀ B : Set ℝ, MeasurableSet B →
      PiK K B = Pi (B ∩ Ioi (-K)) + (B.indicator (fun _ : ℝ => Pi (Iic (-K))) (-K)))
    (hXK : ∀ K : ℝ, 0 < K → IsRealLevyProcess P (XK K) ∧
      IsLevyKhintchineTriplet P (XK K) (bK K) sigma2 (PiK K)) :
    ∀ K : ℝ, 0 < K → ∀ t : NNReal, 0 < t →
      Integrable (fun w => XK K t w ^ n) P := by
  have cappedNegativeJumpMeasureHasLargeAbsoluteMomentV1
      (Pi PiK : Measure ℝ) (K : ℝ) (hK : 0 < K) (n : ℕ)
      (hCap : ∀ B : Set ℝ, MeasurableSet B →
         PiK B = Pi (B ∩ Ioi (-K)) + (B.indicator (fun _ : ℝ => Pi (Iic (-K))) (-K)))
      (hL : (∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂PiK) < ⊤)
      (hPos : (∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂Pi) < ⊤) :
      (∫⁻ x in {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal (|x| ^ n) ∂PiK) < ⊤ := by
    classical
    let S : Set ℝ := {x | 1 ≤ |x|}
    let M := PiK.restrict S
    have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
    have hMass : PiK S < ⊤ := by
      have hle (x : ℝ) : S.indicator (fun _ => (1:ℝ≥0∞)) x ≤ ENNReal.ofReal (min 1 (x ^ 2)) := by
        by_cases hx : x ∈ S
        · have hx' : 1 ≤ |x| := hx
          have hp : 1 ≤ x^2 := by
            have hq : 1 ≤ |x| ^ 2 := one_le_pow₀ hx'
            simpa only [sq_abs] using hq
          simp [hx,min_eq_left hp]
        · simp [hx]
      have h := lintegral_mono (μ := PiK) hle
      rw [lintegral_indicator hS] at h
      have h' : (∫⁻ _ : ℝ in S, (1:ℝ≥0∞) ∂PiK) = PiK S := by
        rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact (h' ▸ h).trans_lt hL
    have hEq : PiK.restrict (Ioi 1) = Pi.restrict (Ioi 1) := by
      ext B hB
      rw [Measure.restrict_apply hB,Measure.restrict_apply hB,hCap _ (hB.inter measurableSet_Ioi)]
      have hsub : B ∩ Ioi 1 ⊆ Ioi (-K) := fun x hx => (show -K < 1 by linarith).trans hx.2
      rw [inter_eq_left.mpr hsub]
      have hnot : -K ∉ B ∩ Ioi (1:ℝ) := fun hh => by
        have : 1 < -K := hh.2
        linarith
      rw [Set.indicator_of_notMem hnot,add_zero]
    have hBad : PiK (Iio (-K)) = 0 := by
      rw [hCap _ measurableSet_Iio]
      have he : Iio (-K) ∩ Ioi (-K) = (∅ : Set ℝ) := by
        ext x
        simp only [mem_inter_iff,mem_Iio,mem_Ioi,mem_empty_iff_false]
        exact ⟨fun h => (not_lt_of_ge h.1.le) h.2,False.elim⟩
      simp [he]
    have hAe : ∀ᵐ x ∂M, -K ≤ x := by
      rw [ae_iff]
      have he : {x : ℝ | ¬ -K ≤ x} = Iio (-K) := by ext x; simp
      rw [he,Measure.restrict_apply measurableSet_Iio]
      exact measure_mono_null inter_subset_left hBad
    let C := ENNReal.ofReal ((max 1 K) ^ n)
    let F (x : ℝ) := (Ioi (1:ℝ)).indicator (fun x => ENNReal.ofReal (x ^ n)) x
    have hF : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)).indicator measurableSet_Ioi
    have hdom : ∀ᵐ x ∂M, ENNReal.ofReal (|x| ^ n) ≤ F x + C := hAe.mono fun x hx => by
      by_cases hx' : 1 < x
      · have hn : 0 ≤ x := (zero_le_one : (0:ℝ) ≤ 1).trans hx'.le
        rw [abs_of_nonneg hn,show F x = ENNReal.ofReal (x ^ n) from indicator_of_mem hx' _]
        exact le_add_right le_rfl
      · have hxm : |x| ≤ max 1 K := by
          apply abs_le.mpr
          exact ⟨(neg_le_neg (le_max_right 1 K)).trans hx,(le_of_not_gt hx').trans (le_max_left 1 K)⟩
        have hle : ENNReal.ofReal (|x| ^ n) ≤ C := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg x) hxm _)
        exact hle.trans (le_add_left le_rfl)
    have hFint : (∫⁻ x, F x ∂M) < ⊤ := by
      rw [show F = (Ioi (1:ℝ)).indicator (fun x => ENNReal.ofReal (x ^ n)) from rfl,lintegral_indicator measurableSet_Ioi]
      calc
        _ ≤ ∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂PiK := lintegral_mono'
          (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl
        _ < ⊤ := by rw [hEq]; exact hPos
    have hCint : (∫⁻ _ : ℝ, C ∂M) < ⊤ := by
      rw [lintegral_const, show M univ = PiK S from by
        rw [show M = PiK.restrict S from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass
    change (∫⁻ x, ENNReal.ofReal (|x|^n) ∂M) < ⊤
    apply (lintegral_mono_ae hdom).trans_lt
    rw [lintegral_add_left hF]
    exact ENNReal.add_lt_top.mpr ⟨hFint,hCint⟩
  have realLevyMarginalPowerMomentFromLargeJumpsV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
      (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
      (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
      (n : ℕ) (hBig : (∫⁻ x in {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal (|x| ^ n) ∂Pi) < ⊤)
      (t : NNReal) (ht : 0 < t) :
      Integrable (fun w => X t w ^ n) P := by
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
    let G (x : ℝ) := (1 + |x|) ^ n
    have hg0 (x : ℝ) : 0 ≤ G x := by dsimp [G]; positivity
    have hgM : Measurable G := by dsimp only [G]; fun_prop
    have hg : Kyprianou.Ch03.IsSubmultiplicative G := by
      refine ⟨hg0,1,zero_lt_one,?_⟩
      intro x y
      rw [one_mul]
      change (1+|x+y|)^n ≤ (1+|x|)^n * (1+|y|)^n
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have h := abs_add_le x y
      nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
    have hgBound (R : ℝ) (_ : 0 ≤ R) :
        ∃ M : ℝ, ∀ x : ℝ, |x| ≤ R → G x ≤ M :=
      ⟨(1+R)^n,fun x hx => pow_le_pow_left₀ (by positivity) (by linarith) _⟩
    let S : Set ℝ := {x | 1 ≤ |x|}
    have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
    have hInt : IntegrableOn G S T.levyMeasure := by
      rw [hPi]
      refine ⟨hgM.aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hLe : ∀ᵐ x ∂(Pi.restrict S),
          ‖G x‖ₑ ≤ ENNReal.ofReal ((2:ℝ)^n) * ENNReal.ofReal (|x|^n) := by
        filter_upwards [ae_restrict_mem hS] with x hx
        change 1 ≤ |x| at hx
        rw [Real.enorm_eq_ofReal (hg0 x),← ENNReal.ofReal_mul (by positivity),← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) _)
      apply (lintegral_mono_ae hLe).trans_lt
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBig
    have hi := (Kyprianou.Ch03.submultiplicativeMomentsIffLargeJumpIntegral P Y hy
        T hYcf G hg hgM hgBound).mp hInt t ht
    have hi' : Integrable (fun w => G (X t w)) P := by simpa [Y,ht.ne'] using hi
    apply hi'.mono'
    · exact ((hX.1 t).pow_const n).aestronglyMeasurable
    · exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  intro K hK t ht
  obtain ⟨hx,hl⟩ := hXK K hK
  have h := cappedNegativeJumpMeasureHasLargeAbsoluteMomentV1 Pi (PiK K) K hK n
    (hCap K hK) hl.2.1 hPos
  exact realLevyMarginalPowerMomentFromLargeJumpsV1 P (XK K) (bK K) sigma2 (PiK K)
    hx hl n h t ht
