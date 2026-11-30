-- Prove2me | solution 1 for Kyprianou.Ch06.expClockActualInverseMeshRewardConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:10:19.006654+00:00
-- url     : https://prove2.me/submissions/5761ed98-9841-4f65-9d6c-01b1d362f882

import Theorems.hex_0e.hex_90.Thm_Kyprianou_Ch06_finiteHorizonInverseMeshPathLimit
import Theorems.hex_8b.hex_cb.Thm_Kyprianou_Ch06_exponentialProductSurvivalWeightedReward
import Theorems.hex_83.hex_b8.Thm_Kyprianou_Ch06_antitoneProductExponentialHorizonLeftContinuous
import Theorems.hex_e1.hex_ed.Thm_Kyprianou_Ch06_independentExponentialClockSupremumRewardTransport
import Theorems.hex_4e.hex_ab.Thm_Kyprianou_Ch06_terminalSingleCellMeshIntegralLimit
import Theorems.hex_31.hex_dd.Thm_Kyprianou_Ch06_inverseClockApproximatesStrictRecordBeforeHorizon
import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Kyprianou.Ch06 ProbabilityTheory
/-- Product exponential observation and terminal mesh convergence. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p beta k0 kb : ℝ) (hp : 0 < p) (hb : 0 ≤ beta)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ)) ∂P) =
        Real.exp (-(s:ℝ)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(s:ℝ)*kb))
    (e : Omega → NNReal) (he : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, (
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P) -
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else Real.exp (-p*((tauNext.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ w, Real.exp (-beta*runningMaximum X (e w) w) ∂P)) := by
  classical
  let Q := expMeasure p
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  let N := P.prod Q
  let T (s : NNReal) (w : Omega) := inverseLocalTime L s w
  let R (t : NNReal) (w : Omega) := Real.exp (-beta*runningMaximum X t w)
  let W (s : NNReal) (w : Omega) := R ((T s w).untopD 0) w
  let U (h : ℝ) (n : ℕ) (z : Omega × ℝ) :=
    if T (h.toNNReal*(n:NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal)
    then W (h.toNNReal*(n:NNReal)) z.1 else 0
  let V (h : ℝ) (n : ℕ) (z : Omega × ℝ) :=
    if T (h.toNNReal*((n+1:ℕ):NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal)
    then W (h.toNNReal*(n:NNReal)) z.1 else 0
  let A (h : ℝ) (n : ℕ) (z : Omega × ℝ) := U h n z - V h n z
  let f (z : Omega × ℝ) := R z.2.toNNReal z.1
  have hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w) :=
    hL.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hLm (t : NNReal) : Measurable (L t) :=
    (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  have hTm (s : NNReal) : AEMeasurable (T s) P := by
    exact Bridges.randomLevelInverseClockAEMeasurableV2 P L (fun _ => s) hLm aemeasurable_const hmono
  have hWm (s : NNReal) : AEMeasurable (W s) P := by
    have ht : AEMeasurable (fun w => (T s w).untopD 0) P := by
      apply (((hTm s).measurable_mk.untopD 0).aemeasurable).congr
      filter_upwards [(hTm s).ae_eq_mk] with w hw
      rw [hw]
    have hm := Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
      (fun w => (T s w).untopD 0) ht
    exact (aemeasurable_const.mul hm).exp
  have hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) := by
    filter_upwards [Bridges.genericCadlag P X hX.2.2.2.2,hX.2.2.2.2,hX.2.1] with w hc hr hz
    exact ⟨hz,fun t => (hr t).1,fun t => by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hc 1 t⟩
  have hRprops : ∀ᵐ w ∂P, Antitone (fun t => R t w) ∧
      ∀ t, 0 ≤ R t w ∧ R t w ≤ 1 := by
    filter_upwards [hpath] with w hw
    obtain ⟨hz,hr,hbd⟩ := hw
    have hn (t : NNReal) : 0 ≤ runningMaximum X t w := by
      rw [runningMaximum,← hz]
      exact le_csSup (hbd t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    refine ⟨?_,fun t => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (hn t))⟩⟩
    intro t u htu
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hb)
    exact csSup_le_csSup (hbd u) ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      (image_mono (Icc_subset_Icc_right htu))
  have h0 : ∀ᵐ w ∂P, T 0 w = 0 := by
    let g (w : Omega) := if T 0 w = ⊤ then (0:ℝ) else
      Real.exp (-p*(((T 0 w).untopD (0:NNReal):NNReal):ℝ))
    have hg : (∫ w, g w ∂P) = 1 := by simpa [g,T] using hK0 0
    have hi : Integrable g P := by
      by_contra hn
      rw [integral_undef hn] at hg
      norm_num at hg
    have hb' : ∀ᵐ w ∂P, 0 ≤ 1-g w := by
      filter_upwards with w
      dsimp [g]
      split_ifs
      · norm_num
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (NNReal.coe_nonneg _)))
    have hInt : (∫ w, 1-g w ∂P) = 0 := by
      rw [integral_sub (integrable_const 1) hi,integral_const,hg]
      simp
    have hz := (integral_eq_zero_iff_of_nonneg_ae hb' ((integrable_const 1).sub hi)).mp hInt
    filter_upwards [hz] with w hw
    change 1-g w = 0 at hw
    have he : g w = 1 := by linarith
    by_cases ht : T 0 w = ⊤
    · simp [g,ht] at he
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [show g w = Real.exp (-p*(u:ℝ)) from by
        dsimp only [g]
        rw [if_neg ht,← hu,WithTop.untopD_coe]] at he
      have hu0 : u = 0 := by
        rw [← Real.exp_zero] at he
        have hh := Real.exp_injective he
        have hc : (u:ℝ) = 0 := by nlinarith [NNReal.coe_nonneg u]
        exact NNReal.coe_injective (by simpa using hc)
      rw [← hu,hu0]
      rfl
  obtain ⟨M,hM,hMeq⟩ := canonicalPathMeasurablePrefixSupremum
  let C (z : Omega × NNReal) := Real.exp (-beta*(M (z.2,fun t => X t z.1)).toReal)
  have hpm : Measurable (fun w t => X t w) := measurable_pi_lambda _ hX.1
  have hC : Measurable C := by
    have hm : Measurable (fun z : Omega × NNReal =>
      (M (z.2,fun t => X t z.1)).toReal) :=
      hM.ennreal_toReal.comp (measurable_snd.prodMk (hpm.comp measurable_fst))
    exact (measurable_const.mul hm).exp
  have hCeq : ∀ᵐ w ∂P, ∀ t, C (w,t) = R t w := by
    filter_upwards [hpath] with w hw
    obtain ⟨hz,hr,hbd⟩ := hw
    intro t
    have hn : 0 ≤ runningMaximum X t w := by
      rw [runningMaximum,← hz]
      exact le_csSup (hbd t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    dsimp [C,R]
    rw [hMeq _ hz hr hbd]
    change Real.exp (-beta*(ENNReal.ofReal (runningMaximum X t w)).toReal) = _
    rw [ENNReal.toReal_ofReal hn]
  have hCAnti : ∀ᵐ w ∂P, Antitone (fun t => C (w,t)) := by
    filter_upwards [hCeq,hRprops] with w he hr
    intro a b hab
    change C (w,b) ≤ C (w,a)
    rw [he,he]
    exact hr.1 hab
  have hCleft := antitoneProductExponentialHorizonLeftContinuous P C hC hCAnti p hp
  have hleft : ∀ᵐ z ∂N, 0 < z.2.toNNReal ∧
      ContinuousWithinAt (fun t => R t z.1) (Iio z.2.toNNReal) z.2.toNNReal := by
    filter_upwards [hCleft,Measure.quasiMeasurePreserving_fst.tendsto_ae hCeq] with z hz he
    refine ⟨hz.1,?_⟩
    have hEq : (fun t => R t z.1) = (fun t => C (z.1,t)) := funext (fun t => (he t).symm)
    rw [hEq]
    exact hz.2
  have hTmono (w : Omega) : Monotone (fun s => T s w) := by
    intro a b hab
    unfold T inverseLocalTime
    exact sInf_le_sInf (image_mono fun t ht => hab.trans_lt ht)
  have hAeq (h : ℝ) (n : ℕ) (z : Omega × ℝ) :
      A h n z = if T (h.toNNReal*(n:NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal) ∧
        ¬ T (h.toNNReal*((n+1:ℕ):NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal)
      then W (h.toNNReal*(n:NNReal)) z.1 else 0 := by
    have hle : h.toNNReal*(n:NNReal) ≤ h.toNNReal*((n+1:ℕ):NNReal) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) (show 0 ≤ h.toNNReal from zero_le)
    let x := T (h.toNNReal*(n:NNReal)) z.1
    let y := T (h.toNNReal*((n+1:ℕ):NNReal)) z.1
    let t := (z.2.toNNReal:WithTop NNReal)
    let v := W (h.toNNReal*(n:NNReal)) z.1
    change (if x < t then v else 0) - (if y < t then v else 0) =
      if x < t ∧ ¬ y < t then v else 0
    have hxy : x ≤ y := hTmono z.1 hle
    by_cases hx : x < t
    · by_cases hy : y < t
      · rw [if_pos hx,if_pos hy,if_neg (fun h => h.2 hy),sub_self]
      · rw [if_pos hx,if_neg hy,if_pos ⟨hx,hy⟩,sub_zero]
    · have hy : ¬ y < t := fun h => hx (hxy.trans_lt h)
      rw [if_neg hx,if_neg hy,if_neg (fun h => hx h.1),sub_zero]
  have hGood : ∀ᵐ z ∂N, (∀ h : ℝ, 0 < h → ∃ n : ℕ,
      0 ≤ A h n z ∧ A h n z ≤ 1 ∧ ∀ k ≠ n, A h k z = 0) ∧
      Tendsto (fun h : ℝ => ∑' n : ℕ, A h n z)
        (nhdsWithin 0 (Ioi 0)) (nhds (f z)) := by
    filter_upwards [hleft,Measure.quasiMeasurePreserving_fst.tendsto_ae h0,
      Measure.quasiMeasurePreserving_fst.tendsto_ae hmono,
      Measure.quasiMeasurePreserving_fst.tendsto_ae hRprops,
      Measure.quasiMeasurePreserving_fst.tendsto_ae
        (inverseClockApproximatesStrictRecordBeforeHorizon P X hX L F hL)] with z hl hz hm hr hc
    have hh := finiteHorizonInverseMeshPathLimit X L z.1 z.2.toNNReal beta hb hl.1 hz hm hr hl.2 hc
    constructor
    · intro h hp'
      obtain ⟨n,hn,hn',hother⟩ := hh.1 h hp'
      refine ⟨n,?_,?_,?_⟩
      · rw [hAeq,if_pos ⟨hn,hn'⟩]; exact (hr.2 _).1
      · rw [hAeq,if_pos ⟨hn,hn'⟩]; exact (hr.2 _).2
      · intro k hk
        rw [hAeq,if_neg (hother k hk)]
    · apply hh.2.congr
      intro h
      apply tsum_congr
      intro n
      rw [hAeq]
  have hprod (s r : NNReal) : Integrable (fun z : Omega × ℝ =>
      if T r z.1 < (z.2.toNNReal:WithTop NNReal) then W s z.1 else 0) N := by
    let TM := (hTm r).mk (T r)
    let WM := (hWm s).mk (W s)
    have hmeas : Measurable (fun z : Omega × ℝ =>
        if TM z.1 < (z.2.toNNReal:WithTop NNReal) then WM z.1 else 0) := by
      apply Measurable.ite
      · exact measurableSet_lt ((hTm r).measurable_mk.comp measurable_fst)
          (Measurable.withTop_coe (continuous_real_toNNReal.measurable.comp measurable_snd))
      · exact (hWm s).measurable_mk.comp measurable_fst
      · exact measurable_const
    apply (integrable_const (1:ℝ)).mono' (hmeas.aemeasurable.congr ?_).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hRprops] with z hz
      change ‖(if T r z.1 < (z.2.toNNReal:WithTop NNReal) then W s z.1 else 0)‖ ≤ 1
      by_cases h : T r z.1 < (z.2.toNNReal:WithTop NNReal)
      · rw [if_pos h,Real.norm_eq_abs,abs_of_nonneg (hz.2 _).1]; exact (hz.2 _).2
      · rw [if_neg h]; norm_num
    · filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (hTm r).ae_eq_mk,
        Measure.quasiMeasurePreserving_fst.tendsto_ae (hWm s).ae_eq_mk] with z ht hw
      change (if TM z.1 < (z.2.toNNReal:WithTop NNReal) then WM z.1 else 0) =
        (if T r z.1 < (z.2.toNNReal:WithTop NNReal) then W s z.1 else 0)
      rw [show TM z.1 = T r z.1 from ht.symm,show WM z.1 = W s z.1 from hw.symm]
  have hAm (h : ℝ) (hh : 0 < h) (n : ℕ) : AEStronglyMeasurable (A h n) N :=
    ((hprod _ _).sub (hprod _ _)).aestronglyMeasurable
  have hfM : AEStronglyMeasurable f N := by
    apply ((hC.comp (measurable_fst.prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))).aemeasurable.congr ?_).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hCeq] with z hz
    exact hz _
  have hfB : ∀ᵐ z ∂N, ‖f z‖ ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hRprops] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (hz.2 _).1]
    exact (hz.2 _).2
  have hlim := terminalSingleCellMeshIntegralLimit N A (fun _ => f) f
    (∫ z, f z ∂N) hAm (fun h hh => hGood.mono (fun _ hw => hw.1 h hh))
    (hGood.mono (fun _ hw => hw.2)) (fun _ => hfM) (fun _ => hfB)
    (Eventually.of_forall fun _ => tendsto_const_nhds) tendsto_const_nhds
  have htransport := independentExponentialClockSupremumRewardTransport P X hX p beta hp hb e he hExp hInd
  change (∫ z, f z ∂N) = _ at htransport
  rw [htransport] at hlim
  apply (tendsto_congr' _).mp hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  apply tsum_congr
  intro n
  have hWb (s : NNReal) : ∀ᵐ w ∂P, 0 ≤ W s w ∧ W s w ≤ 1 :=
    hRprops.mono (fun _ hw => hw.2 _)
  rw [show (∫ z, A h n z ∂N) = (∫ z, U h n z ∂N) - ∫ z, V h n z ∂N from
      integral_sub (hprod _ _) (hprod _ _)]
  have hU := exponentialProductSurvivalWeightedReward P
    (T (h.toNNReal*(n:NNReal))) (W (h.toNNReal*(n:NNReal))) (hTm _) (hWm _) (hWb _) p hp
  have hV := exponentialProductSurvivalWeightedReward P
    (T (h.toNNReal*((n+1:ℕ):NNReal))) (W (h.toNNReal*(n:NNReal))) (hTm _) (hWm _) (hWb _) p hp
  change (∫ z, U h n z ∂N) = _ at hU
  change (∫ z, V h n z ∂N) = _ at hV
  rw [hU,hV]
  congr 1
  all_goals
    apply integral_congr_ae
    filter_upwards with w
    dsimp [T,W,R]
    split_ifs <;> try rfl
    all_goals rw [← Real.exp_add]; congr 1; ring
