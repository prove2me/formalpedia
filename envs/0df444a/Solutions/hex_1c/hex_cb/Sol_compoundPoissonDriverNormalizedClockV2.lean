-- Prove2me | solution 1 for compoundPoissonDriverNormalizedClockV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:40:34.713169+00:00
-- url     : https://prove2.me/submissions/6a4c4043-8c95-48ec-8be7-42d49975fefb

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Theorems.hex_38.hex_87.Thm_Kyprianou_Ch01_iidRealMarkStrongLawBridge
import Theorems.hex_ff.hex_69.Thm_ProbabilityTheory_IsCompoundPoissonDriver_iIndepFun_interarrival
import Theorems.hex_55.hex_63.Thm_ProbabilityTheory_IsCompoundPoissonDriver_ae_strictMono_arrival
import Theorems.hex_4f.hex_9b.Thm_ProbabilityTheory_IsCompoundPoissonDriver_ae_tendsto_arrival
import Theorems.hex_fa.hex_91.Thm_ProbabilityTheory_IsCompoundPoissonDriver_ae_interarrival_pos
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
import Theorems.hex_11.hex_01.Thm_ProbabilityTheory_lt_jumpCount_iff
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Ring
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
set_option autoImplicit false

theorem exponentialTimeFirstAbsoluteMomentFinite (r : Real) (hr : 0 < r) :
    Integrable (fun x : Real => x) (expMeasure r) := by
  change Integrable (fun x : Real => x) (volume.withDensity (exponentialPDF r))
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hfin : ∀ᵐ x : Real ∂ volume, exponentialPDF r x < ⊤ := by
    exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  apply (integrable_withDensity_iff hm hfin).mpr
  have hInt : IntegrableOn (fun x : Real => r*(x*Real.exp (-(r*x)))) (Ioi (0:Real)) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1:Real)) (s := (1:Real)) (b := r) (by norm_num) (by norm_num) hr
    have h1 : IntegrableOn (fun x : Real => x*Real.exp (-(r*x))) (Ioi (0:Real)) := by
      simpa only [Real.rpow_one,neg_mul] using h0
    exact Integrable.const_mul h1 r
  have he : (fun x : Real => x*(exponentialPDF r x).toReal) =
      (Ioi (0:Real)).indicator (fun x : Real => r*(x*Real.exp (-(r*x)))) := by
    funext x
    by_cases hx : 0 < x
    · rw [exponentialPDF_of_nonneg hx.le,ENNReal.toReal_ofReal (by positivity),
        Set.indicator_of_mem (show x ∈ Ioi (0:Real) from hx)]
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0:Real) from hx)]
      rcases (lt_or_eq_of_le (not_lt.mp hx)) with hneg|hzero
      · rw [exponentialPDF_of_neg hneg,ENNReal.toReal_zero,mul_zero]
      · simp [hzero]
  rw [he]
  exact hInt.integrable_indicator measurableSet_Ioi

open Filter Set ProbabilityTheory
open scoped NNReal Topology
set_option autoImplicit false

theorem positiveLinearArrivalUpperBoundGivesPoissonClock
    (A : Nat → Real) (hm : StrictMono A) (htop : Tendsto A atTop atTop)
    (h0 : 0 < A 0) (K : Real) (hK : 0 < K)
    (hBound : ∀ᶠ n : Nat in atTop, A n ≤ K*((n:Real)+1)) :
    let N := fun t : NNReal => jumpCount A (t:Real)
    let T := fun n : Nat => match n with | 0 => 0 | i+1 => Real.toNNReal (A i)
    Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧ (∀ n, N (T n)=n) ∧
      ∀ᶠ t in atTop, 1/(2*K) ≤ (N t:Real)/(t:Real) := by
  let N := fun t : NNReal => jumpCount A (t:Real)
  let T := fun n : Nat => match n with | 0 => 0 | i+1 => Real.toNNReal (A i)
  change Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧ (∀ n, N (T n)=n) ∧
      ∀ᶠ t in atTop, 1/(2*K) ≤ (N t:Real)/(t:Real)
  have hApos (n : Nat) : 0 < A n := h0.trans_le (hm.monotone (Nat.zero_le n))
  have hT0 : ∀ n, N (T n)=n := by
    intro n
    cases n with
    | zero =>
      change jumpCount A 0 = 0
      apply Nat.eq_zero_of_not_pos
      intro h
      exact (not_le_of_gt h0) ((lt_jumpCount_iff hm htop 0 0).mp h)
    | succ n =>
      change jumpCount A (Real.toNNReal (A n):Real) = n+1
      rw [Real.coe_toNNReal _ (hApos n).le]
      have hlo : n < jumpCount A (A n) := (lt_jumpCount_iff hm htop n (A n)).mpr le_rfl
      have hnhi : ¬ n+1 < jumpCount A (A n) := fun h =>
        (not_le_of_gt (hm (Nat.lt_succ_self n))) ((lt_jumpCount_iff hm htop (n+1) (A n)).mp h)
      omega
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (Real.toNNReal (A n))] with t ht
    have ht' : A n ≤ (t:Real) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr ht)
    exact (Nat.le_of_lt ((lt_jumpCount_iff hm htop n (t:Real)).mpr ht'))
  have hT : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    obtain ⟨j,hj⟩ := eventually_atTop.1 (tendsto_atTop.1 htop (t:Real))
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    cases n with
    | zero => omega
    | succ i =>
      have hi : j ≤ i := by omega
      change t ≤ Real.toNNReal (A i)
      exact NNReal.coe_le_coe.mp ((hj i hi).trans (Real.le_coe_toNNReal _))
  refine ⟨hN,hT,hT0,?_⟩
  filter_upwards [hN.eventually hBound,(tendsto_atTop.1 hN) 1,eventually_ge_atTop (1:NNReal)]
    with t hb hn ht
  have hb' : A (N t) ≤ K * ((N t:Real)+1) := hb
  have hN1 : 1 ≤ (N t:Real) := by exact_mod_cast hn
  have ht1 : 1 ≤ (t:Real) := by exact_mod_cast ht
  have ht0 : 0 < (t:Real) := by linarith
  have hA : (t:Real) < A (N t) := by
    apply lt_of_not_ge
    intro h
    exact (lt_irrefl (N t)) ((lt_jumpCount_iff hm htop (N t) (t:Real)).mpr h)
  apply (le_div_iff₀ ht0).mpr
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (show 0 < 2*K by positivity)).mpr
  nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hN1)]


open Kyprianou.Ch07
theorem solution
    {Xi : Type} [MeasurableSpace Xi] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (tau W : Nat → Xi → Real) (r : NNReal) (F : Measure Real)
    (h : IsCompoundPoissonDriver tau W r F Q) (hr : 0 < r)
    (R : NNReal → Xi → Real)
    (hR : ∀ᵐ w ∂ Q, ∃ K : Real, ∀ᶠ t : NNReal in atTop, |R t w / (t:Real)| ≤ K) :
    ∀ᵐ w ∂ Q, ∃ (N : NNReal → Nat) (T : Nat → NNReal) (g e : NNReal → Real) (c K : Real),
      0<c ∧ Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧ (∀ n, N (T n) = n) ∧
      (∀ᶠ t in atTop, c ≤ g t) ∧ (∀ᶠ t in atTop, |e t| ≤ K) ∧
      ∀ t : NNReal, (compoundPoisson 0 tau W (t:Real) w + R t w)/(t:Real) =
        g t * iidMarkAverage W (N t) w + e t := by
  have hr' : 0 < (r:Real) := by exact_mod_cast hr
  have hInt : Integrable (tau 0) Q := by
    have hmap := (h.law_interarrival 0).map_eq
    have hprob : Integrable (fun x : Real => x) (Q.map (tau 0)) := by
      rw [hmap]
      exact exponentialTimeFirstAbsoluteMomentFinite (r:Real) hr'
    exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : Real => x) (Q.map (tau 0)))
      (h.measurable_interarrival 0).aemeasurable).mp hprob
  have hIdent (n : Nat) : IdentDistrib (tau n) (tau 0) Q Q :=
    ⟨(h.measurable_interarrival n).aemeasurable,(h.measurable_interarrival 0).aemeasurable,
      (h.law_interarrival n).map_eq.trans (h.law_interarrival 0).map_eq.symm⟩
  let C := max (1:Real) ((∫ w,tau 0 w ∂ Q)+1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSLLN := Kyprianou.Ch01.iidRealMarkStrongLawBridge Q tau hInt h.iIndepFun_interarrival hIdent
  filter_upwards [hSLLN,h.ae_strictMono_arrival hr,h.ae_tendsto_arrival hr,h.ae_interarrival_pos hr,hR]
    with w hS hmono htop hpos hR'
  have hArr : ∀ᶠ n : Nat in atTop, arrival tau n w ≤ C*((n:Real)+1) := by
    let μ := ∫ ω,tau 0 ω ∂ Q
    have hE : ∀ᶠ n : Nat in atTop, (n:Real)⁻¹ * ∑ k ∈ Finset.range n,tau k w < μ+1 :=
      hS.eventually (gt_mem_nhds (show μ < μ+1 by linarith))
    have hSucc : Tendsto Nat.succ atTop atTop := tendsto_add_atTop_nat 1
    filter_upwards [hSucc.eventually hE] with n hn
    have hnR : 0 < ((n+1:Nat):Real) := by positivity
    have hn' : arrival tau n w / ((n+1:Nat):Real) < μ+1 := by
      simpa only [Nat.succ_eq_add_one,arrival,div_eq_inv_mul] using hn
    have hh := le_of_lt ((div_lt_iff₀ hnR).mp hn')
    have hc : μ+1 ≤ C := le_max_right _ _
    have ht := hh.trans (mul_le_mul_of_nonneg_right hc hnR.le)
    simpa only [Nat.cast_add,Nat.cast_one] using ht
  let N := fun t : NNReal => jumpCount (fun n => arrival tau n w) (t:Real)
  let T := fun n : Nat => match n with | 0 => 0 | i+1 => Real.toNNReal (arrival tau i w)
  let g := fun t : NNReal => (N t:Real)/(t:Real)
  have hpos0 : 0 < arrival tau 0 w := by simpa [arrival] using hpos 0
  obtain ⟨hN,hT,hSample,hg⟩ :=
    positiveLinearArrivalUpperBoundGivesPoissonClock (fun n => arrival tau n w)
      hmono htop hpos0 C hC hArr
  obtain ⟨K,hK⟩ := hR'
  refine ⟨N,T,g,fun t => R t w/(t:Real),1/(2*C),K,by positivity,hN,hT,hSample,hg,hK,?_⟩
  intro t
  change (compoundPoisson 0 tau W (t:Real) w + R t w)/(t:Real) =
    ((N t:Real)/(t:Real)) * iidMarkAverage W (N t) w + R t w/(t:Real)
  rw [add_div]
  congr 1
  simp only [compoundPoisson,piecewisePath,zero_mul,add_zero,zero_add]
  change (∑ i ∈ Finset.range (N t), W i w)/(t:Real) =
      (N t:Real)/(t:Real) * iidMarkAverage W (N t) w
  unfold iidMarkAverage
  by_cases hzero : N t = 0
  · simp [hzero]
  have hj : (N t:Real) ≠ 0 := by exact_mod_cast hzero
  simp only [div_eq_mul_inv]
  calc
    _ = ((N t:Real)*(N t:Real)⁻¹) * (∑ i ∈ Finset.range (N t), W i w) * (t:Real)⁻¹ := by
      rw [mul_inv_cancel₀ hj,one_mul]
    _ = _ := by ring
