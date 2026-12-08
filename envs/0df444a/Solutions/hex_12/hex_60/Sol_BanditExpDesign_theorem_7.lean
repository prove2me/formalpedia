-- Prove2me | solution 1 for BanditExpDesign.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T10:17:05.761787+00:00
-- url     : https://prove2.me/submissions/d25afe4e-e11e-479a-b7f7-e92eaa6b84a2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic
import Definitions.hex_0e.hex_e4.Def_StochasticBandit
import Definitions.hex_cf.hex_0b.Def_BanditPolicy
import Definitions.hex_e3.hex_92.Def_BanditExpDesign_EXP3EG

set_option autoImplicit false
open scoped BigOperators
namespace AdaptiveDesignBridge

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def activeSoftmax (S : Finset A) (z : A → ℝ) (i : A) :=
  Real.exp (z i) / ∑ j ∈ S, Real.exp (z j)

/-- If active logits differ by at most B above a given active arm,
that arm has softmax share at least exp(-B)/|S|. -/
theorem activeSoftmax_floor (S : Finset A) (z : A → ℝ) {i : A} (hi : i ∈ S)
    {B : ℝ} (hB : ∀ j ∈ S, z j - z i ≤ B) :
    Real.exp (-B) / (S.card:ℝ) ≤ activeSoftmax S z i := by
  have hcard : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  have hZ : 0 < ∑ j ∈ S, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i,hi⟩
  have hZ' : (∑ j ∈ S, Real.exp (z j)) ≤ (S.card:ℝ) * Real.exp (z i+B) := by
    calc
      _ ≤ ∑ j ∈ S, Real.exp (z i+B) := Finset.sum_le_sum (fun j hj =>
        Real.exp_le_exp.mpr (by linarith [hB j hj]))
      _ = _ := by simp [nsmul_eq_mul]
  unfold activeSoftmax
  apply (div_le_div_iff₀ hcard hZ).mpr
  calc
    Real.exp (-B) * (∑ j ∈ S, Real.exp (z j)) ≤
        Real.exp (-B)*((S.card:ℝ)*Real.exp (z i+B)) :=
      mul_le_mul_of_nonneg_left hZ' (Real.exp_pos _).le
    _ = Real.exp (z i) * (S.card:ℝ) := by
      rw [← mul_assoc, mul_comm (Real.exp (-B)) (S.card:ℝ), mul_assoc, ← Real.exp_add]
      rw [show -B+(z i+B)=z i by ring, mul_comm]

noncomputable def forcedActivePolicy (S : Finset A) (z : A → ℝ) (q : ℝ) (i : A) :=
  if i ∈ S then (1-((Fintype.card A:ℝ)-S.card)*q) * activeSoftmax S z i else q

/-- Separates the deterministic explore floor from a stochastic reward
model. An inactive arm receives the exploration mass; a surviving arm's
bounded logit separation prevents that arm's propensity collapsing. -/
theorem forcedActivePolicy_floor (S : Finset A) (z : A → ℝ) {q B : ℝ}
    (hB0 : 0 ≤ B) (hq0 : 0 < q) (hq : q ≤ 1/(Fintype.card A:ℝ))
    (hspread : ∀ i ∈ S, ∀ j ∈ S, z j-z i ≤ B) (i : A) :
    Real.exp (-B) * q ≤ forcedActivePolicy S z q i := by
  let k := (Fintype.card A:ℝ)
  let s := (S.card:ℝ)
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hqs : k*q ≤ 1 := by
    have H := (le_div_iff₀ hk).mp hq
    simpa [k,mul_comm] using H
  unfold forcedActivePolicy
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hs : 0 < s := by dsimp [s]; exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
    have H := activeSoftmax_floor S z hi (hspread i hi)
    have hmass : s*q ≤ 1-(k-s)*q := by nlinarith only [hqs]
    have hy : 0 ≤ 1-(k-s)*q := (mul_nonneg hs.le hq0.le).trans hmass
    calc
      Real.exp (-B) * q = (s*q)*(Real.exp (-B)/s) := by field_simp [hs.ne'] <;> ring
      _ ≤ (1-(k-s)*q)*(Real.exp (-B)/s) :=
        mul_le_mul_of_nonneg_right hmass (div_nonneg (Real.exp_pos _).le hs.le)
      _ ≤ (1-(k-s)*q)*activeSoftmax S z i := mul_le_mul_of_nonneg_left H hy
  · rw [if_neg hi]
    have E : Real.exp (-B) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    simpa using mul_le_mul_of_nonneg_right E hq0.le

/-- Exact exploration floor with time-decaying q. This is purely a
one-step bound given active logits, not yet a statement connecting
the public EXP3EG recursion and its logits. -/
theorem forcedActivePolicy_inverse (S : Finset A) (z : A → ℝ) {q B : ℝ}
    (hB0 : 0 ≤ B) (hq0 : 0 < q) (hq : q ≤ 1/(Fintype.card A:ℝ))
    (hspread : ∀ i ∈ S, ∀ j ∈ S, z j-z i ≤ B) (i : A) :
    1 / forcedActivePolicy S z q i ≤ Real.exp B / q := by
  have h := forcedActivePolicy_floor S z hB0 hq0 hq hspread i
  have hpos : 0 < Real.exp (-B)*q := mul_pos (Real.exp_pos _) hq0
  calc
    1 / forcedActivePolicy S z q i ≤ 1 / (Real.exp (-B)*q) :=
      one_div_le_one_div_of_le hpos h
    _ = Real.exp B / q := by
      rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul,one_mul]

/-- The gap condition is invariant under elimination using the
previous active maximum. The maximum survives, so the active set never
empties, and the next-step logit spread remains bounded. -/
theorem survivors_nonempty_logit_gap (S : Finset A) (f : A → ℝ)
    {top : A} (htop : top ∈ S) (hmax : ∀ i ∈ S, f i ≤ f top)
    {T η B : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) (hηT : η*T ≤ B) :
    let S' := S.filter (fun i => f top - f i ≤ T)
    top ∈ S' ∧ ∀ i ∈ S', ∀ j ∈ S', (η*f j)-(η*f i) ≤ B := by
  dsimp only
  constructor
  · exact Finset.mem_filter.mpr ⟨htop,by simpa using hT⟩
  · intro i hi j hj
    have H := (Finset.mem_filter.mp hi).2
    have J := hmax j (Finset.mem_filter.mp hj).1
    calc
      η*f j-η*f i = η*(f j-f i) := by ring
      _ ≤ η*T := mul_le_mul_of_nonneg_left (by linarith) hη
      _ ≤ B := hηT

end AdaptiveDesignBridge

open MeasureTheory
open scoped BigOperators
namespace AdaptiveDesignBridge

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def ipwPairCoeff (p : A → ℝ) (i j a : A) :=
  if a=i then 1/p i else if a=j then -1/p j else 0

/-- Under a one-step arm randomization, exactly one arm can contribute.
A signed IPW contrast therefore has the difference of the two means
without assumptions about cross-arm reward dependence. -/
theorem ipwPair_first (p m : A → ℝ) {i j : A} (h : i ≠ j)
    (hi : p i ≠ 0) (hj : p j ≠ 0) :
    (∑ a, p a * ipwPairCoeff p i j a * m a) = m i-m j := by
  have E (a : A) : p a * ipwPairCoeff p i j a * m a =
      (if a=i then m i else 0) - (if a=j then m j else 0) := by
    by_cases h1 : a=i
    · subst a
      simp [ipwPairCoeff,h] <;> field_simp [hi] <;> ring
    · by_cases h2 : a=j
      · subst a
        simp [ipwPairCoeff,h1] <;> field_simp [hj] <;> ring
      · simp [ipwPairCoeff,h1,h2]
  simp_rw [E,Finset.sum_sub_distrib]
  simp

/-- The one-step second moment is the sum of two inverse propensity
terms, not their product and not their squared reciprocals. -/
theorem ipwPair_second (p v : A → ℝ) {i j : A} (h : i ≠ j)
    (hi : p i ≠ 0) (hj : p j ≠ 0) :
    (∑ a, p a * (ipwPairCoeff p i j a)^2 * v a) = v i/p i+v j/p j := by
  have E (a : A) : p a * (ipwPairCoeff p i j a)^2 * v a =
      (if a=i then v i/p i else 0) + (if a=j then v j/p j else 0) := by
    by_cases h1 : a=i
    · subst a
      simp [ipwPairCoeff,h] <;> field_simp [hi] <;> ring
    · by_cases h2 : a=j
      · subst a
        simp [ipwPairCoeff,h1] <;> field_simp [hj] <;> ring
      · simp [ipwPairCoeff,h1,h2]
  simp_rw [E,Finset.sum_add_distrib]
  simp

/-- Bounded-scale one-step exponential inequality. This is the
deterministic-variance ingredient of a martingale Bernstein proof;
no independence across rounds is used. -/
theorem centeredStep_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ℝ) {lam v : ℝ}
    (hX : Integrable X μ) (h2 : Integrable (fun ω => (X ω)^2) μ)
    (hE : Integrable (fun ω => Real.exp (lam*X ω)) μ)
    (hmean : (∫ ω, X ω ∂μ)=0) (hv : (∫ ω, (X ω)^2 ∂μ) ≤ v)
    (hsmall : ∀ᵐ ω ∂μ, |lam*X ω| ≤ 1) :
    (∫ ω, Real.exp (lam*X ω) ∂μ) ≤ Real.exp (lam^2*v) := by
  have hh : ∀ᵐ ω ∂μ, Real.exp (lam*X ω) ≤
      (1+lam*X ω)+(lam^2)*(X ω)^2 := by
    filter_upwards [hsmall] with ω hw
    have H := le_trans (le_abs_self (Real.exp (lam*X ω)-1-lam*X ω))
      (Real.abs_exp_sub_one_sub_id_le hw)
    linarith only [H, show (lam*X ω)^2 = lam^2*(X ω)^2 by ring]
  have hI0 : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have hI1 : Integrable (fun ω => lam * X ω) μ := hX.const_mul _
  have hI2 : Integrable (fun ω => lam ^ 2 * (X ω)^2) μ := h2.const_mul _
  calc
    (∫ ω, Real.exp (lam*X ω) ∂μ) ≤ ∫ ω, (1+lam*X ω)+(lam^2)*(X ω)^2 ∂μ :=
      integral_mono_ae hE ((hI0.add hI1).add hI2) hh
    _ = 1+lam^2*(∫ ω, (X ω)^2 ∂μ) := by
      have H12 := integral_add (hI0.add hI1) hI2
      have H01 := integral_add hI0 hI1
      simp only [Pi.add_apply] at H12 H01
      rw [H12,H01]
      simp [integral_const_mul,hmean]
    _ ≤ 1+lam^2*v := add_le_add_right (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) _
    _ ≤ Real.exp (lam^2*v) := by simpa [add_comm] using Real.add_one_le_exp (lam^2*v)

end AdaptiveDesignBridge

namespace AdaptiveDesignBridge

/-- A fixed-horizon scale needs no union over time. Choosing it to
simultaneously control increment magnitude and accumulated variance
avoids an extra logarithm in the rate. -/
theorem fixedHorizon_rate_scale {n α D V : ℝ} (hn : 1 ≤ n) (hα : α ≤ 1) (hD : 1 ≤ D)
    (hV : V ≤ D*n^(1+α)) :
    ∃ lam : ℝ, 0 < lam ∧
      (∀ u : ℝ, |u| ≤ D*n^α → |lam*u| ≤ 1) ∧
      lam^2*V ≤ 1 ∧
      lam*n / Real.sqrt (n^(1-α)) = 1/D := by
  let r : ℝ := (1+α)/2
  let s : ℝ := (1-α)/2
  let m := n^r
  let lam : ℝ := 1/(D*m)
  have hn0 : 0 < n := by linarith
  have hm : 0 < m := Real.rpow_pos_of_pos hn0 _
  have hs : 0 < n^s := Real.rpow_pos_of_pos hn0 _
  have hD0 : 0 < D := by linarith
  have hden : 0 < D*m := mul_pos hD0 hm
  have hlam : 0 < lam := one_div_pos.mpr hden
  have hsq : m^2 = n^(1+α) := by
    calc
      m^2 = n^r * n^r := by simp [m,pow_two]
      _ = n^(r+r) := (Real.rpow_add hn0 _ _).symm
      _ = n^(1+α) := by congr 1; dsimp [r]; ring
  have hsplit : m*n^s = n := by
    calc
      m*n^s = n^(r+s) := (Real.rpow_add hn0 _ _).symm
      _ = n^(1:ℝ) := by congr 1; dsimp [r,s]; ring
      _ = n := Real.rpow_one _
  refine ⟨lam,hlam,?_,?_,?_⟩
  · intro u hu
    have H : n^α ≤ m := Real.rpow_le_rpow_of_exponent_le hn (by dsimp [r]; linarith)
    rw [abs_mul,abs_of_pos hlam]
    calc
      lam*|u| ≤ lam*(D*m) :=
        mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left H hD0.le)) hlam.le
      _ = 1 := one_div_mul_cancel hden.ne'
  · have H : V ≤ (D*m)^2 := by
      rw [← hsq] at hV
      calc
        V ≤ D*m^2 := hV
        _ ≤ D^2*m^2 := mul_le_mul_of_nonneg_right (by simpa [pow_two] using mul_le_mul_of_nonneg_right hD hD0.le) (sq_nonneg _)
        _ = (D*m)^2 := by ring
    calc
      lam^2*V ≤ lam^2*(D*m)^2 := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = 1 := by dsimp [lam]; field_simp [hden.ne',hD0.ne',hm.ne']
  · have hh : Real.sqrt (n^(1-α)) = n^s := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn0.le]
      congr 1
      dsimp [s]
      ring
    rw [hh]
    dsimp only [lam]
    calc
      (1 / (D*m)) * n / n^s = (1 / (D*m)) * (m*n^s) / n^s :=
        congrArg (fun x => (1 / (D*m)) * x / n^s) hsplit.symm
      _ = 1/D := by field_simp [hD0.ne',hm.ne',hs.ne']

theorem fixedHorizon_exp_budget {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2/Real.exp 1) :
    2*Real.exp (1-2*Real.log (2/δ)) ≤ δ := by
  have hd : 0 < 2/δ := by positivity
  have H := (le_div_iff₀ (Real.exp_pos 1)).mp hδ'
  have H' : Real.exp 1 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith only [H,mul_comm δ (Real.exp 1)])
  have hlog : 1 ≤ Real.log (2/δ) :=
    (Real.le_log_iff_exp_le hd).mpr H'
  calc
    2*Real.exp (1-2*Real.log (2/δ)) ≤ 2*Real.exp (-Real.log (2/δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = δ := by rw [Real.exp_neg,Real.exp_log hd]; field_simp

end AdaptiveDesignBridge

open BanditAlgorithm
open scoped BigOperators
namespace BanditExpDesign

/-- Within the history horizon the corrected active-set EXP3EG
recursion keeps active logit gaps at most 2. -/
theorem runState_logit_gap_le_two {K n : ℕ} [NeZero K] (α δ : ℝ)
    (h : BanditHistory K n) (s : ℕ) (hs : s ≤ n) :
    ∀ i ∈ (runState α δ h s).1, ∀ j ∈ (runState α δ h s).1,
      learningRate K δ s * (runState α δ h s).2 j -
        learningRate K δ s * (runState α δ h s).2 i ≤ 2 := by
  cases s with
  | zero =>
    intro i _ j _
    simp [runState,initState]
  | succ s =>
    have Hs : s < n := Nat.lt_of_succ_le hs
    let st := runState α δ h s
    let y := h ⟨s,Hs⟩
    let f : Fin K → ℝ := fun a => st.2 a +
      if a=y.1 then y.2 / statePropensity K α δ s st a else 0
    let R : ℝ := Real.sqrt (constC K δ * ((s+1:ℕ):ℝ))
    have hne : st.1.Nonempty := runState_active_nonempty (K := K) (α := α) (δ := δ) h s
    have H : runState α δ h (s+1) =
        (st.1.filter (fun a => ¬(activeMax st.1 f - f a > 2*R)), f) := by
      rw [runState, dif_pos Hs]
      rfl
    rw [H]
    intro i hi j hj
    have hi' : activeMax st.1 f - f i ≤ 2*R :=
      le_of_not_gt (Finset.mem_filter.mp hi).2
    have hj' : f j ≤ activeMax st.1 f := by
      rw [activeMax,dif_pos hne]
      exact Finset.le_sup' f (Finset.mem_filter.mp hj).1
    have hgap : f j-f i ≤ 2*R := by linarith
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    change (1/R)*f j - (1/R)*f i ≤ 2
    by_cases hz : R=0
    · simp [hz]
    · have hp : 0 < R := lt_of_le_of_ne hR (Ne.symm hz)
      calc
        (1/R)*f j - (1/R)*f i = (f j-f i)/R := by ring
        _ ≤ 2 := (div_le_iff₀ hp).mpr hgap

/-- This establishes the exploration floor for the exact published
state recursion, not a stand-in model of the policy. -/
theorem statePropensity_explore_floor {K n : ℕ} [NeZero K] (α δ : ℝ)
    (hα : 0 ≤ α) (h : BanditHistory K n) (s : ℕ) (hs : s ≤ n) (i : Fin K) :
    Real.exp (-2) * exploreProb K α (s+1) ≤
      statePropensity K α δ s (runState α δ h s) i := by
  let st := runState α δ h s
  let f (a : Fin K) := learningRate K δ s * st.2 a
  let q := exploreProb K α (s+1)
  have hc : (st.1ᶜ.card : ℝ) = (K:ℝ)-(st.1.card:ℝ) := by
    have H : st.1ᶜ.card + st.1.card = K := by simp [Finset.card_compl_add_card]
    have J : (st.1ᶜ.card:ℝ)+(st.1.card:ℝ)=(K:ℝ) := by exact_mod_cast H
    linarith
  have E := AdaptiveDesignBridge.forcedActivePolicy_floor st.1 f
    (q := q) (B := 2) (by norm_num) (exploreProb_pos (K := K) (α := α) s)
    (by simpa only [Fintype.card_fin] using exploreProb_le (K := K) hα s)
    (runState_logit_gap_le_two α δ h s hs) i
  have J : AdaptiveDesignBridge.forcedActivePolicy st.1 f q i =
      statePropensity K α δ s st i := by
    unfold AdaptiveDesignBridge.forcedActivePolicy statePropensity
    by_cases hi : i ∈ st.1
    · simp [hi,hc,Fintype.card_fin,AdaptiveDesignBridge.activeSoftmax,f,q,div_eq_mul_inv,mul_assoc]
    · simp [hi,q]
  rw [J] at E
  exact E

end BanditExpDesign

open MeasureTheory ProbabilityTheory
namespace BanditAlgorithm

/-- Integrate a measurable statistic of the exact published history
by conditioning on the previous history and then integrating the
next observation. The explicit integrability hypothesis is essential. -/
theorem banditMeasure_integral_succ {k n : ℕ} (ν : StochasticBandit k)
    (π : BanditPolicy k) (f : BanditHistory k (n+1) → ℝ)
    (hI : Integrable f (banditMeasure ν π (n+1))) :
    (∫ h, f h ∂(banditMeasure ν π (n+1))) =
      ∫ h, ∫ z, f (Fin.snoc (α := fun _ => Fin k × ℝ) h z) ∂(banditStepKernel ν π n h)
        ∂(banditMeasure ν π n) := by
  let prev := banditMeasure ν π n
  let κ := banditStepKernel ν π n
  let snoc (p : BanditHistory k n × (Fin k × ℝ)) : BanditHistory k (n+1) :=
    Fin.snoc (α := fun _ => Fin k × ℝ) p.1 p.2
  have hm : Measurable snoc := measurable_banditHistorySnoc
  change Integrable f ((prev.compProd κ).map snoc) at hI
  have H := (integrable_map_measure hI.aestronglyMeasurable hm.aemeasurable).mp hI
  change (∫ h, f h ∂((prev.compProd κ).map snoc)) = _
  rw [integral_map hm.aemeasurable hI.aestronglyMeasurable]
  exact Measure.integral_compProd H

/-- One step further: the next observation is an arm and its reward.
Conditioning on the actual arm requires only that arm's reward law. -/
theorem banditStep_integral {k n : ℕ} (ν : StochasticBandit k)
    (π : BanditPolicy k) (h : BanditHistory k n) (f : Fin k × ℝ → ℝ)
    (hI : Integrable f (banditStepKernel ν π n h)) :
    (∫ z, f z ∂(banditStepKernel ν π n h)) =
      ∫ a, ∫ r, f (a,r) ∂(ν.P a) ∂(π.select n h) := by
  unfold banditStepKernel at hI ⊢
  rw [ProbabilityTheory.integral_compProd hI]
  simp [banditRewardKernel,Kernel.comap_apply] <;> rfl

end BanditAlgorithm

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
open scoped ENNReal BigOperators
namespace BanditExpDesign

theorem selectionLaw_integral {K n : ℕ} [NeZero K] (α δ : ℝ) (hα : 0 ≤ α)
    (h : BanditHistory K n) (f : Fin K → ℝ) :
    (∫ a, f a ∂(selectionLaw K α δ h)) =
      ∑ a, statePropensity K α δ n (runState α δ h n) a * f a := by
  let p := statePropensity K α δ n (runState α δ h n)
  have hp (a : Fin K) : 0 ≤ p a := (propensity_pos (δ := δ) hα h n a).le
  have H (a : Fin K) : Integrable f (ENNReal.ofReal (p a) • Measure.dirac a) :=
    (integrable_dirac (a := a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold selectionLaw
  rw [integral_finsetSum_measure (fun a _ => H a)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  change ENNReal.toReal (ENNReal.ofReal (p a)) * f a = p a * f a
  rw [ENNReal.toReal_ofReal (hp a)]

/-- The expected signed IPW statistic under the actual history-to-next
observation kernel of the exact reviewed EXP3EG definition. -/
theorem step_pairIPW_first {K n : ℕ} [NeZero K] (α δ : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (ν : StochasticBandit K) (h : BanditHistory K n) {i j : Fin K} (hij : i ≠ j)
    (hI : Integrable (fun z : Fin K×ℝ =>
      AdaptiveDesignBridge.ipwPairCoeff (statePropensity K α δ n (runState α δ h n)) i j z.1 * z.2)
      (banditStepKernel ν (exp3eg K α δ hα) n h)) :
    (∫ z, AdaptiveDesignBridge.ipwPairCoeff (statePropensity K α δ n (runState α δ h n)) i j z.1 * z.2
      ∂(banditStepKernel ν (exp3eg K α δ hα) n h)) = ate ν i j := by
  let p := statePropensity K α δ n (runState α δ h n)
  let c := AdaptiveDesignBridge.ipwPairCoeff p i j
  change (∫ z, c z.1*z.2 ∂(banditStepKernel ν (exp3eg K α δ hα) n h)) = _
  rw [banditStep_integral ν _ h (fun z => c z.1*z.2) hI]
  change (∫ a, ∫ r, c a*r ∂(ν.P a) ∂(selectionLaw K α δ h)) = _
  have E (a : Fin K) : (∫ r, c a*r ∂(ν.P a)) = c a*(∫ r, r ∂(ν.P a)) :=
    integral_const_mul (c a) id
  simp_rw [E]
  rw [selectionLaw_integral α δ hα.1 h]
  change (∑ a, p a*(c a*banditArmMean ν a)) = banditArmMean ν i-banditArmMean ν j
  simp_rw [← mul_assoc]
  have hp (a : Fin K) : 0 < p a := propensity_pos (δ := δ) hα.1 h n a
  exact AdaptiveDesignBridge.ipwPair_first p (banditArmMean ν) hij (hp i).ne' (hp j).ne'

/-- Exact one-step second moment under the conditioned EXP3EG kernel.
This is before centering, which only subtracts the squared mean. -/
theorem step_pairIPW_second {K n : ℕ} [NeZero K] (α δ : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (ν : StochasticBandit K) (h : BanditHistory K n) {i j : Fin K} (hij : i ≠ j)
    (hI : Integrable (fun z : Fin K×ℝ =>
      (AdaptiveDesignBridge.ipwPairCoeff (statePropensity K α δ n (runState α δ h n)) i j z.1 * z.2)^2)
      (banditStepKernel ν (exp3eg K α δ hα) n h)) :
    let p := statePropensity K α δ n (runState α δ h n)
    (∫ z, (AdaptiveDesignBridge.ipwPairCoeff p i j z.1 * z.2)^2
      ∂(banditStepKernel ν (exp3eg K α δ hα) n h)) =
      (∫ r, r^2 ∂(ν.P i))/p i + (∫ r, r^2 ∂(ν.P j))/p j := by
  let p := statePropensity K α δ n (runState α δ h n)
  let c := AdaptiveDesignBridge.ipwPairCoeff p i j
  let v (a : Fin K) := ∫ r, r^2 ∂(ν.P a)
  change (∫ z, (c z.1*z.2)^2 ∂(banditStepKernel ν (exp3eg K α δ hα) n h)) = v i/p i+v j/p j
  rw [banditStep_integral ν _ h (fun z => (c z.1*z.2)^2) hI]
  change (∫ a, ∫ r, (c a*r)^2 ∂(ν.P a) ∂(selectionLaw K α δ h)) = _
  simp_rw [mul_pow,integral_const_mul]
  rw [selectionLaw_integral α δ hα.1 h]
  change (∑ a, p a*((c a)^2*v a)) = v i/p i+v j/p j
  simp_rw [← mul_assoc]
  have hp (a : Fin K) : 0 < p a := propensity_pos (δ := δ) hα.1 h n a
  exact AdaptiveDesignBridge.ipwPair_second p v hij (hp i).ne' (hp j).ne'

end BanditExpDesign

open BanditAlgorithm
namespace BanditExpDesign

/-- Extending a history does not change any already-computed state.
The condition s ≤ n matters because the state freezes at exhaustion. -/
theorem runState_snoc_le {K n : ℕ} (α δ : ℝ)
    (h : BanditHistory K n) (z : Fin K × ℝ) (s : ℕ) (H : s ≤ n) :
    runState α δ (Fin.snoc (α := fun _ => Fin K × ℝ) h z) s = runState α δ h s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs : s < n := Nat.lt_of_succ_le H
    have Hs : s<n+1 := Nat.lt_succ_of_lt hs
    rw [runState,dif_pos Hs,runState,dif_pos hs,ih (Nat.le_of_lt hs)]
    have E : Fin.snoc (α := fun _ => Fin K × ℝ) h z ⟨s,Hs⟩ = h ⟨s,hs⟩ := by
      simp [Fin.snoc,hs]
    rw [E]

theorem runState_snoc_next {K n : ℕ} (α δ : ℝ)
    (h : BanditHistory K n) (z : Fin K × ℝ) :
    runState α δ (Fin.snoc (α := fun _ => Fin K × ℝ) h z) (n+1) =
      stateStep K α δ n (runState α δ h n) z := by
  rw [runState,dif_pos (Nat.lt_succ_self n),runState_snoc_le α δ h z n le_rfl]
  simp [Fin.snoc]

noncomputable def centeredContrast {K n : ℕ} (ν : StochasticBandit K) (α δ : ℝ)
    (h : BanditHistory K n) (i j : Fin K) : ℝ :=
  ipwEstimate α δ h n i - ipwEstimate α δ h n j - (n:ℝ)*ate ν i j

theorem centeredContrast_snoc {K n : ℕ} (ν : StochasticBandit K) (α δ : ℝ)
    (h : BanditHistory K n) (z : Fin K × ℝ) {i j : Fin K} (hij : i ≠ j) :
    centeredContrast ν α δ (Fin.snoc (α := fun _ => Fin K × ℝ) h z) i j =
      centeredContrast ν α δ h i j +
      (AdaptiveDesignBridge.ipwPairCoeff (statePropensity K α δ n (runState α δ h n)) i j z.1 * z.2
        - ate ν i j) := by
  unfold centeredContrast ipwEstimate
  rw [runState_snoc_next]
  rcases z with ⟨a,y⟩
  simp only [stateStep, Nat.cast_add,Nat.cast_one]
  by_cases hi : a=i
  · subst a
    simp [AdaptiveDesignBridge.ipwPairCoeff,hij,Ne.symm hij,div_eq_mul_inv] <;> ring

  · by_cases hj : a=j
    · subst a
      simp [AdaptiveDesignBridge.ipwPairCoeff,hi,hij,Ne.symm hij,div_eq_mul_inv] <;> ring

    · simp [AdaptiveDesignBridge.ipwPairCoeff,hi,Ne.symm hi,hj,Ne.symm hj] <;> ring


end BanditExpDesign

open MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

/-- An exponential bound at each conditional step accumulates
multiplicatively along the exact history law. This step is reusable
for another fixed-time or time-uniform bound but is not such a bound
by itself. -/
theorem centeredContrast_succ_exp {K n : ℕ} (ν : StochasticBandit K)
    (π : BanditPolicy K) (α δ lam budget : ℝ) {i j : Fin K} (hij : i ≠ j)
    (hI0 : Integrable (fun h => Real.exp (lam*centeredContrast ν α δ h i j)) (banditMeasure ν π n))
    (hI1 : Integrable (fun h => Real.exp (lam*centeredContrast ν α δ h i j)) (banditMeasure ν π (n+1)))
    (hIout : Integrable (fun h => ∫ z,
      Real.exp (lam*centeredContrast ν α δ (Fin.snoc (α := fun _ => Fin K×ℝ) h z) i j)
      ∂(banditStepKernel ν π n h)) (banditMeasure ν π n))
    (hmgf : ∀ᵐ h ∂(banditMeasure ν π n),
      (∫ z, Real.exp (lam*(AdaptiveDesignBridge.ipwPairCoeff
        (statePropensity K α δ n (runState α δ h n)) i j z.1*z.2 - ate ν i j))
        ∂(banditStepKernel ν π n h)) ≤ Real.exp budget) :
    (∫ h, Real.exp (lam*centeredContrast ν α δ h i j) ∂(banditMeasure ν π (n+1))) ≤
      Real.exp budget * (∫ h, Real.exp (lam*centeredContrast ν α δ h i j) ∂(banditMeasure ν π n)) := by
  let f (h : BanditHistory K (n+1)) := Real.exp (lam*centeredContrast ν α δ h i j)
  let prev := banditMeasure ν π n
  let κ := banditStepKernel ν π n
  let F (h : BanditHistory K n) (z : Fin K×ℝ) :=
    f (Fin.snoc (α := fun _ => Fin K×ℝ) h z)
  rw [banditMeasure_integral_succ ν π f hI1,← integral_const_mul]
  refine integral_mono_ae hIout (hI0.const_mul _) ?_
  filter_upwards [hmgf] with h hh
  have E (z : Fin K×ℝ) : F h z = Real.exp (lam*centeredContrast ν α δ h i j) *
      Real.exp (lam*(AdaptiveDesignBridge.ipwPairCoeff
        (statePropensity K α δ n (runState α δ h n)) i j z.1*z.2 - ate ν i j)) := by
    dsimp only [F,f]
    rw [centeredContrast_snoc ν α δ h z hij,mul_add,Real.exp_add]
  change (∫ z, F h z ∂(κ h)) ≤ Real.exp budget * Real.exp (lam*centeredContrast ν α δ h i j)
  simp_rw [E,integral_const_mul]
  rw [mul_comm (Real.exp budget)]
  exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

end BanditExpDesign

open MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

noncomputable def centeredStep {K n : ℕ} (ν : StochasticBandit K) (α δ : ℝ)
    (h : BanditHistory K n) (i j : Fin K) (z : Fin K×ℝ) : ℝ :=
  AdaptiveDesignBridge.ipwPairCoeff (statePropensity K α δ n (runState α δ h n)) i j z.1*z.2 -
    ate ν i j

/-- An elementary orthogonality identity at each exact history.
The earlier cumulative score is constant under the one-step
conditional law. -/
theorem conditional_centered_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : ℝ) (Z : Ω → ℝ)
    (hZ : Integrable Z μ) (hZ2 : Integrable (fun z => (Z z)^2) μ)
    (hzero : (∫ z, Z z ∂μ)=0) :
    (∫ z, (S+Z z)^2 ∂μ) = S^2+(∫ z, (Z z)^2 ∂μ) := by
  have E (z : Ω) : (S+Z z)^2 = ((S^2)+(2*S)*Z z)+(Z z)^2 := by ring
  have hC : Integrable (fun _ : Ω => S^2) μ := integrable_const _
  have hL : Integrable (fun z => (2*S)*Z z) μ := hZ.const_mul _
  simp_rw [E]
  have H12 := integral_add (hC.add hL) hZ2
  have H01 := integral_add hC hL
  simp only [Pi.add_apply] at H12 H01
  rw [H12,H01]
  simp [integral_const_mul,hzero]

/-- Accumulated second moment grows by at most the conditional
second moment of the new centered increment. Only its zero conditional
mean, not independence of successive draws, kills the cross term. -/
theorem centeredContrast_succ_square {K n : ℕ} (ν : StochasticBandit K)
    (π : BanditPolicy K) (α δ v : ℝ) {i j : Fin K} (hij : i ≠ j)
    (hI0 : Integrable (fun h => (centeredContrast ν α δ h i j)^2) (banditMeasure ν π n))
    (hI1 : Integrable (fun h => (centeredContrast ν α δ h i j)^2) (banditMeasure ν π (n+1)))
    (hIout : Integrable (fun h => ∫ z,
      (centeredContrast ν α δ (Fin.snoc (α := fun _ => Fin K×ℝ) h z) i j)^2
      ∂(banditStepKernel ν π n h)) (banditMeasure ν π n))
    (hcond : ∀ᵐ h ∂(banditMeasure ν π n),
      Integrable (centeredStep ν α δ h i j) (banditStepKernel ν π n h) ∧
      Integrable (fun z => (centeredStep ν α δ h i j z)^2) (banditStepKernel ν π n h) ∧
      (∫ z, centeredStep ν α δ h i j z ∂(banditStepKernel ν π n h)) = 0 ∧
      (∫ z, (centeredStep ν α δ h i j z)^2 ∂(banditStepKernel ν π n h)) ≤ v) :
    (∫ h, (centeredContrast ν α δ h i j)^2 ∂(banditMeasure ν π (n+1))) ≤
      (∫ h, (centeredContrast ν α δ h i j)^2 ∂(banditMeasure ν π n))+v := by
  let f (h : BanditHistory K (n+1)) := (centeredContrast ν α δ h i j)^2
  rw [banditMeasure_integral_succ ν π f hI1]
  have hv : Integrable (fun _ : BanditHistory K n => v) (banditMeasure ν π n) := integrable_const _
  have hcut : (∫ h, (centeredContrast ν α δ h i j)^2 + v ∂(banditMeasure ν π n)) =
      (∫ h, (centeredContrast ν α δ h i j)^2 ∂(banditMeasure ν π n))+v := by
    rw [integral_add hI0 hv,integral_const]
    simp
  rw [← hcut]
  refine integral_mono_ae hIout (hI0.add hv) ?_
  filter_upwards [hcond] with h H
  obtain ⟨hZ,hZ2,hzero,hv⟩ := H
  have E (z : Fin K×ℝ) : f (Fin.snoc (α := fun _ => Fin K×ℝ) h z) =
      (centeredContrast ν α δ h i j + centeredStep ν α δ h i j z)^2 := by
    dsimp only [f,centeredStep]
    rw [centeredContrast_snoc ν α δ h z hij]
  simp_rw [E,conditional_centered_square _ _ hZ hZ2 hzero]
  exact add_le_add_right hv _

end BanditExpDesign

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

theorem arm_abs_le_one_ae {K : ℕ} (ν : StochasticBandit K) (hν : RewardsBounded ν) (a : Fin K) :
    ∀ᵐ r ∂(ν.P a), |r| ≤ 1 := by
  have h : ∀ᵐ r ∂(ν.P a), r ∈ Icc (-1:ℝ) 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr (hν a)
  filter_upwards [h] with r hr
  exact abs_le.mpr hr

theorem bounded_arm_mean {K : ℕ} (ν : StochasticBandit K) (hν : RewardsBounded ν) (a : Fin K) :
    |banditArmMean ν a| ≤ 1 := by
  unfold banditArmMean
  have ha := arm_abs_le_one_ae ν hν a
  have hI : Integrable (fun r : ℝ => r) (ν.P a) :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 1 (by simpa [Real.norm_eq_abs] using ha)
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae hI.abs (integrable_const 1) ha).trans_eq (by simp))

theorem bounded_arm_second {K : ℕ} (ν : StochasticBandit K) (hν : RewardsBounded ν) (a : Fin K) :
    (∫ r, r^2 ∂(ν.P a)) ≤ 1 := by
  have ha : ∀ᵐ r ∂(ν.P a), r^2 ≤ 1 := by
    filter_upwards [arm_abs_le_one_ae ν hν a] with r hr
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hr
  have hI : Integrable (fun r : ℝ => r^2) (ν.P a) :=
    Integrable.of_bound (by fun_prop) 1 (by
      filter_upwards [ha] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
      exact hr)
  exact (integral_mono_ae hI (integrable_const 1) ha).trans_eq (by simp)

theorem step_abs_reward_le_one_ae {K n : ℕ} (ν : StochasticBandit K) (hν : RewardsBounded ν)
    (π : BanditPolicy K) (h : BanditHistory K n) :
    ∀ᵐ z ∂(banditStepKernel ν π n h), |z.2| ≤ 1 := by
  unfold banditStepKernel
  have H : MeasurableSet {z : Fin K × ℝ | |z.2| ≤ 1} :=
    measurableSet_le measurable_snd.abs measurable_const
  refine (Kernel.ae_compProd_iff H).mpr (ae_of_all _ ?_)
  intro a
  exact arm_abs_le_one_ae ν hν a

end BanditExpDesign

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

theorem centered_second_le_raw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (m : ℝ)
    (hX : Integrable X μ) (h2 : Integrable (fun z => (X z)^2) μ)
    (hm : (∫ z, X z ∂μ)=m) :
    (∫ z, (X z-m)^2 ∂μ) ≤ ∫ z, (X z)^2 ∂μ := by
  have E (z : Ω) : (X z-m)^2 = ((X z)^2-(2*m)*X z)+m^2 := by ring
  have hC : Integrable (fun _ : Ω => m^2) μ := integrable_const _
  have hL : Integrable (fun z => (2*m)*X z) μ := hX.const_mul _
  have H := integral_add (h2.sub hL) hC
  have His := integral_sub h2 hL
  simp only [Pi.sub_apply] at H
  simp_rw [E]
  rw [H,His,integral_const_mul,hm,integral_const]
  simp
  nlinarith [sq_nonneg m]

/-- Integrability, mean-zero, true second moment and increment size
under a finite, fixed observed history. No independence across rounds
is assumed. The reward support is the original mission assumption. -/
theorem step_centered_moment_bounds {K n : ℕ} [NeZero K]
    (α δ : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (ν : StochasticBandit K) (hν : RewardsBounded ν)
    (h : BanditHistory K n) {i j : Fin K} (hij : i ≠ j) :
    let p := statePropensity K α δ n (runState α δ h n)
    let B := 1/p i + 1/p j
    let μ := banditStepKernel ν (exp3eg K α δ hα) n h
    let Z := centeredStep ν α δ h i j
    Measurable Z ∧ Integrable Z μ ∧ Integrable (fun z => (Z z)^2) μ ∧
      (∫ z, Z z ∂μ)=0 ∧ (∫ z, (Z z)^2 ∂μ) ≤ B ∧
      ∀ᵐ z ∂μ, |Z z| ≤ B+2 := by
  let p := statePropensity K α δ n (runState α δ h n)
  let c := AdaptiveDesignBridge.ipwPairCoeff p i j
  let B := 1/p i + 1/p j
  let μ := banditStepKernel ν (exp3eg K α δ hα) n h
  let X (z : Fin K×ℝ) := c z.1*z.2
  let Z := centeredStep ν α δ h i j
  have hp (a : Fin K) : 0 < p a := propensity_pos (δ := δ) hα.1 h n a
  have hB : 0 ≤ B := add_nonneg (one_div_nonneg.mpr (hp i).le) (one_div_nonneg.mpr (hp j).le)
  have hc (a : Fin K) : |c a| ≤ B := by
    change |AdaptiveDesignBridge.ipwPairCoeff p i j a| ≤ _
    by_cases H : a=i
    · rw [AdaptiveDesignBridge.ipwPairCoeff,if_pos H,abs_of_nonneg (one_div_nonneg.mpr (hp i).le)]
      exact le_add_of_nonneg_right (one_div_nonneg.mpr (hp j).le)
    · by_cases J : a=j
      · rw [AdaptiveDesignBridge.ipwPairCoeff,if_neg H,if_pos J,neg_div,abs_neg,
          abs_of_nonneg (one_div_nonneg.mpr (hp j).le)]
        exact le_add_of_nonneg_left (one_div_nonneg.mpr (hp i).le)
      · simpa [AdaptiveDesignBridge.ipwPairCoeff,H,J] using hB
  have mm : |ate ν i j| ≤ 2 := by
    unfold ate
    calc
      _ ≤ |banditArmMean ν i| + |banditArmMean ν j| := abs_sub _ _
      _ ≤ 2 := by linarith [bounded_arm_mean ν hν i,bounded_arm_mean ν hν j]
  have hX : Measurable X := ((measurable_of_countable c).comp measurable_fst).mul measurable_snd
  have hX' : ∀ᵐ z ∂μ, |X z| ≤ B := by
    filter_upwards [step_abs_reward_le_one_ae ν hν (exp3eg K α δ hα) h] with z hz
    change |c z.1*z.2| ≤ B
    rw [abs_mul]
    exact (mul_le_mul (hc z.1) hz (abs_nonneg _) hB).trans_eq (mul_one B)
  have hX0 : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable B
    (by simpa only [Real.norm_eq_abs] using hX')
  have hX2 : Integrable (fun z => (X z)^2) μ := by
    apply Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (B^2)
    filter_upwards [hX'] with z hz
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hZ : Measurable Z := hX.sub measurable_const
  have hZ' : ∀ᵐ z ∂μ, |Z z| ≤ B+2 := by
    filter_upwards [hX'] with z hz
    change |X z-ate ν i j| ≤ _
    exact (abs_sub _ _).trans (add_le_add hz mm)
  have hZ0 : Integrable Z μ := hX0.sub (integrable_const _)
  have hZ2 : Integrable (fun z => (Z z)^2) μ := by
    apply Integrable.of_bound (hZ.pow_const 2).aestronglyMeasurable ((B+2)^2)
    filter_upwards [hZ'] with z hz
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have h1 : (∫ z, X z ∂μ) = ate ν i j := step_pairIPW_first α δ hα ν h hij hX0
  have h2 := step_pairIPW_second α δ hα ν h hij hX2
  have v : (∫ z, (X z)^2 ∂μ) ≤ B := by
    change (∫ z, (c z.1*z.2)^2 ∂μ) ≤ B
    rw [h2]
    exact add_le_add (div_le_div_of_nonneg_right (bounded_arm_second ν hν i) (hp i).le)
      (div_le_div_of_nonneg_right (bounded_arm_second ν hν j) (hp j).le)
  refine ⟨hZ,hZ0,hZ2,?_,(centered_second_le_raw X _ hX0 hX2 h1).trans v,hZ'⟩
  change (∫ z, X z-ate ν i j ∂μ) = 0
  rw [integral_sub hX0 (integrable_const _),h1,integral_const]
  simp

end BanditExpDesign

open BanditAlgorithm
namespace BanditExpDesign

/-- Finite-history instance of the EC.7-style exploration guarantee.
The inverse bound holds even if earlier rewards in the history are
arbitrary: bounded rewards are needed for the score, not the policy. -/
theorem statePropensity_inverse_le {K n : ℕ} [NeZero K] (α δ : ℝ)
    (hα : 0 ≤ α) (h : BanditHistory K n) (s : ℕ) (hs : s ≤ n) (i : Fin K) :
    1 / statePropensity K α δ s (runState α δ h s) i ≤
      constC' K * (((s+1:ℕ):ℝ)^α) := by
  let t : ℝ := ((s+1:ℕ):ℝ)
  let q := exploreProb K α (s+1)
  have hk : (1:ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have ht : 0 < t := by dsimp [t]; positivity
  have ha : 0 < t^α := Real.rpow_pos_of_pos ht _
  have E := statePropensity_explore_floor α δ hα h s hs i
  have hq : 0 < q := exploreProb_pos (K := K) (α := α) s
  have hb : 0 < Real.exp (-2)*q := mul_pos (Real.exp_pos _) hq
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [pow_two,← Real.exp_add]; norm_num
  have H : 1/(Real.exp (-2)*q) = (K:ℝ)*Real.exp 2*(t^α) := by
    change 1/(Real.exp (-2)*(1/((K:ℝ)*(t^α)))) = _
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos 2).ne', (lt_of_lt_of_le zero_lt_one hk).ne', ha.ne']
    <;> ring
  calc
    _ ≤ 1/(Real.exp (-2)*q) := one_div_le_one_div_of_le hb E
    _ = _ := H
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ ha.le
      rw [constC',he]
      have hK : (K:ℝ) ≤ (K:ℝ)^2 := by
        simpa [pow_two] using mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ K by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg (Real.exp 1)),sq_nonneg (K:ℝ)]

end BanditExpDesign

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

noncomputable def exp3egBudget (K : ℕ) : ℝ := 2+2*constC' K

theorem exp3egBudget_one_le (K : ℕ) : 1 ≤ exp3egBudget K := by
  have H : 0 ≤ constC' K := by unfold constC'; positivity
  unfold exp3egBudget
  linarith

theorem measurable_centeredContrast {K n : ℕ} (ν : StochasticBandit K)
    (α δ : ℝ) (i j : Fin K) :
    Measurable (fun h : BanditHistory K n => centeredContrast ν α δ h i j) := by
  have H (a : Fin K) : Measurable (fun h : BanditHistory K n => ipwEstimate α δ h n a) :=
    (measurable_pi_apply a).comp (measurable_runState (K := K) (α := α) (δ := δ) n).snd
  exact ((H i).sub (H j)).sub measurable_const

theorem step_inc_bound_at_horizon {K n N : ℕ} [NeZero K] (α δ : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (ν : StochasticBandit K) (hν : RewardsBounded ν) (h : BanditHistory K n)
    (hn : n < N) {i j : Fin K} (hij : i ≠ j) :
    (∀ᵐ z ∂(banditStepKernel ν (exp3eg K α δ hα) n h),
      |centeredStep ν α δ h i j z| ≤ exp3egBudget K*(N:ℝ)^α) ∧
    (∫ z, (centeredStep ν α δ h i j z)^2 ∂(banditStepKernel ν (exp3eg K α δ hα) n h))
      ≤ (2*constC' K)*(N:ℝ)^α := by
  let p := statePropensity K α δ n (runState α δ h n)
  have hc : 0 ≤ constC' K := by unfold constC'; positivity
  have ht : (1:ℝ) ≤ N := by exact_mod_cast (Nat.one_le_of_lt hn)
  have hpow : 1 ≤ (N:ℝ)^α := Real.one_le_rpow ht hα.1
  have hx : (((n+1:ℕ):ℝ)^α) ≤ (N:ℝ)^α :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hα.1
  have H (a : Fin K) : 1/p a ≤ constC' K *(N:ℝ)^α :=
    (statePropensity_inverse_le α δ hα.1 h n le_rfl a).trans (mul_le_mul_of_nonneg_left hx hc)
  have HB : 1/p i+1/p j ≤ (2*constC' K)*(N:ℝ)^α := by linarith only [H i,H j]
  have C : 1/p i+1/p j+2 ≤ exp3egBudget K*(N:ℝ)^α := by
    unfold exp3egBudget
    linarith
  obtain ⟨_,_,_,_,hV,hZ⟩ := step_centered_moment_bounds α δ hα ν hν h hij
  exact ⟨hZ.mono (fun _ hz => hz.trans C),hV.trans HB⟩

/-- Bounded observations imply an almost-sure bounded centered
cumulative score under the exact history measure, with no bound assumed
on counterfactual rewards at the same time. -/
theorem centeredContrast_abs_le_horizon_ae {K : ℕ} [NeZero K] (α δ : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (ν : StochasticBandit K) (hν : RewardsBounded ν)
    {i j : Fin K} (hij : i ≠ j) (N n : ℕ) (hn : n ≤ N) :
    ∀ᵐ h ∂(banditMeasure ν (exp3eg K α δ hα) n),
      |centeredContrast ν α δ h i j| ≤ (n:ℝ)*(exp3egBudget K*(N:ℝ)^α) := by
  induction n with
  | zero =>
    exact ae_of_all _ fun h => by simp [centeredContrast,ipwEstimate,runState,initState]
  | succ n ih =>
    let π := exp3eg K α δ hα
    let snoc (p : BanditHistory K n × (Fin K×ℝ)) : BanditHistory K (n+1) :=
      Fin.snoc (α := fun _ => Fin K×ℝ) p.1 p.2
    have hm : Measurable snoc := measurable_banditHistorySnoc
    let B := exp3egBudget K*(N:ℝ)^α
    have HS : MeasurableSet {h : BanditHistory K (n+1) |
        |centeredContrast ν α δ h i j| ≤ ((n+1:ℕ):ℝ)*B} :=
      measurableSet_le (measurable_centeredContrast ν α δ i j).abs measurable_const
    rw [banditMeasure,ae_map_iff hm.aemeasurable HS]
    refine (Measure.ae_compProd_iff (hm HS)).mpr ?_
    filter_upwards [ih (Nat.le_of_succ_le hn)] with h hh
    filter_upwards [(step_inc_bound_at_horizon α δ hα ν hν h
      (Nat.lt_of_succ_le hn) hij).1] with z hz
    change |centeredContrast ν α δ (Fin.snoc (α := fun _ => Fin K×ℝ) h z) i j| ≤ ((n+1:ℕ):ℝ)*B
    rw [centeredContrast_snoc ν α δ h z hij]
    change |centeredContrast ν α δ h i j + centeredStep ν α δ h i j z| ≤ _
    exact (abs_add_le ..).trans (by push_cast; linarith only [hh,hz])

end BanditExpDesign

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

/-- After an integrable statistic of the next history is pulled back,
its conditional integral is integrable under the preceding history. -/
theorem history_inner_integrable {K n : ℕ} (ν : StochasticBandit K) (π : BanditPolicy K)
    (f : BanditHistory K (n+1) → ℝ)
    (hI : Integrable f (banditMeasure ν π (n+1))) :
    Integrable (fun h => ∫ z, f (Fin.snoc (α := fun _ => Fin K×ℝ) h z)
      ∂(banditStepKernel ν π n h)) (banditMeasure ν π n) := by
  let prev := banditMeasure ν π n
  let κ := banditStepKernel ν π n
  let snoc (p : BanditHistory K n × (Fin K×ℝ)) : BanditHistory K (n+1) :=
    Fin.snoc (α := fun _ => Fin K×ℝ) p.1 p.2
  have hm : Measurable snoc := measurable_banditHistorySnoc
  change Integrable f ((prev.compProd κ).map snoc) at hI
  have H := (integrable_map_measure hI.aestronglyMeasurable hm.aemeasurable).mp hI
  change Integrable (f ∘ snoc) ((Kernel.const Unit prev ⊗ₖ Kernel.prodMkLeft Unit κ) ()) at H
  simpa only [Kernel.const_apply,Kernel.prodMkLeft_apply,Function.comp_apply] using H.integral_compProd

theorem centeredContrast_integrable_stats {K n : ℕ} [NeZero K]
    (α δ : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (ν : StochasticBandit K) (hν : RewardsBounded ν)
    {i j : Fin K} (hij : i ≠ j) (lam : ℝ) :
    let μ := banditMeasure ν (exp3eg K α δ hα) n
    let X (h : BanditHistory K n) := centeredContrast ν α δ h i j
    Integrable (fun h => |X h|) μ ∧ Integrable (fun h => (X h)^2) μ ∧
      Integrable (fun h => Real.exp (lam*X h)) μ := by
  let μ := banditMeasure ν (exp3eg K α δ hα) n
  let X (h : BanditHistory K n) := centeredContrast ν α δ h i j
  let B := (n:ℝ)*(exp3egBudget K*(n:ℝ)^α)
  have hX : Measurable X := measurable_centeredContrast ν α δ i j
  have H : ∀ᵐ h ∂μ, |X h| ≤ B :=
    centeredContrast_abs_le_horizon_ae α δ hα ν hν hij n n le_rfl
  constructor
  · apply Integrable.of_bound hX.abs.aestronglyMeasurable B
    filter_upwards [H] with h hh
    simpa only [Real.norm_eq_abs,abs_abs] using hh
  · constructor
    · apply Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (B^2)
      filter_upwards [H] with h hh
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    · apply Integrable.of_bound (hX.const_mul lam).exp.aestronglyMeasurable (Real.exp (|lam| * B))
      filter_upwards [H] with h hh
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

end BanditExpDesign

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

theorem exp3eg_path_second_moment {K : ℕ} [NeZero K] (α δ : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (ν : StochasticBandit K) (hν : RewardsBounded ν)
    {i j : Fin K} (hij : i ≠ j) (N n : ℕ) (hn : n ≤ N) :
    (∫ h, (centeredContrast ν α δ h i j)^2 ∂(banditMeasure ν (exp3eg K α δ hα) n)) ≤
      (n:ℝ)*((2*constC' K)*(N:ℝ)^α) := by
  induction n with
  | zero => simp [centeredContrast,ipwEstimate,runState,initState]
  | succ n ih =>
    let π := exp3eg K α δ hα
    let V := (2*constC' K)*(N:ℝ)^α
    let X (m : ℕ) (h : BanditHistory K m) := (centeredContrast ν α δ h i j)^2
    have HI (m : ℕ) : Integrable (X m) (banditMeasure ν π m) :=
      (centeredContrast_integrable_stats (n := m) α δ hα ν hν hij 0).2.1
    have hC : ∀ᵐ h ∂(banditMeasure ν π n),
        Integrable (centeredStep ν α δ h i j) (banditStepKernel ν π n h) ∧
        Integrable (fun z => (centeredStep ν α δ h i j z)^2) (banditStepKernel ν π n h) ∧
        (∫ z, centeredStep ν α δ h i j z ∂(banditStepKernel ν π n h)) = 0 ∧
        (∫ z, (centeredStep ν α δ h i j z)^2 ∂(banditStepKernel ν π n h)) ≤ V := by
      exact ae_of_all _ fun h => by
        obtain ⟨_,h1,h2,h3,_,_⟩ := step_centered_moment_bounds α δ hα ν hν h hij
        exact ⟨h1,h2,h3,(step_inc_bound_at_horizon α δ hα ν hν h
          (Nat.lt_of_succ_le hn) hij).2⟩
    have H := centeredContrast_succ_square ν π α δ V hij (HI n) (HI (n+1))
      (history_inner_integrable ν π (X (n+1)) (HI (n+1))) hC
    exact H.trans (by push_cast; linarith only [ih (Nat.le_of_succ_le hn)])

theorem integral_abs_le_sqrt_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hI1 : Integrable (fun z => |X z|) μ) (hI2 : Integrable (fun z => (X z)^2) μ) :
    (∫ z, |X z| ∂μ) ≤ Real.sqrt (∫ z, (X z)^2 ∂μ) := by
  let m := ∫ z, |X z| ∂μ
  have E (z : Ω) : (|X z|-m)^2 = ((X z)^2-(2*m)*|X z|)+m^2 := by rw [sub_sq,sq_abs]; ring
  have hC : Integrable (fun _ : Ω => m^2) μ := integrable_const _
  have hL : Integrable (fun z => (2*m)*|X z|) μ := hI1.const_mul _
  have H := integral_add (hI2.sub hL) hC
  have H' := integral_sub hI2 hL
  simp only [Pi.sub_apply] at H
  have F : 0 ≤ ∫ z, (|X z|-m)^2 ∂μ := integral_nonneg (fun z => sq_nonneg (|X z|-m))
  simp_rw [E] at F
  rw [H,H',integral_const_mul,integral_const] at F
  change 0 ≤ (∫ z, (X z)^2 ∂μ) - (2*m)*m + μ.real univ • m^2 at F
  simp at F
  apply Real.le_sqrt_of_sq_le
  change m^2 ≤ _
  linarith only [F, show 2*m*m=2*m^2 by ring]

private theorem expectedRate_normalize {n : ℝ} (hn : 0 < n) (α A : ℝ) (hA : 0 ≤ A) :
    (1/n)*Real.sqrt (n*(A*n^α)) = Real.sqrt A / Real.sqrt (n^(1-α)) := by
  let r : ℝ := (1+α)/2
  let s : ℝ := (1-α)/2
  have H : n*(A*n^α) = A*n^(1+α) := by rw [Real.rpow_add hn,Real.rpow_one]; ring
  have R : Real.sqrt (n^(1+α)) = n^r := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]
    congr 1 <;> (dsimp [r]; ring)
  have S : Real.sqrt (n^(1-α)) = n^s := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]
    congr 1 <;> (dsimp [s]; ring)
  have E : n^r*n^s=n := by
    rw [← Real.rpow_add hn,show r+s=(1:ℝ) by dsimp [r,s]; ring,Real.rpow_one]
  rw [H,Real.sqrt_mul hA,R,S]
  apply (eq_div_iff (Real.rpow_pos_of_pos hn s).ne').mpr
  calc
    (1/n)*(Real.sqrt A*n^r)*n^s = (1/n)*Real.sqrt A*(n^r*n^s) := by ring
    _ = _ := by rw [E]; field_simp [hn.ne']

/-- The expected-error clause of the exact reviewed goal. This stronger
form is valid for any δ in the policy definition, since propensity
control did not use a fixed confidence level. -/
theorem exp3eg_expected_error {K n : ℕ} [NeZero K] (α δ : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (ν : StochasticBandit K) (hν : RewardsBounded ν)
    {i j : Fin K} (hij : i ≠ j) (hn : 1 ≤ n) :
    Integrable (fun h => |ateEstimate α δ h n i j-ate ν i j|)
      (banditMeasure ν (exp3eg K α δ hα) n) ∧
      estimationError ν (exp3eg K α δ hα) n
        (fun h => ateEstimate α δ h n i j) i j ≤
          Real.sqrt (2*constC' K) / Real.sqrt ((n:ℝ)^(1-α)) := by
  let μ := banditMeasure ν (exp3eg K α δ hα) n
  let X (h : BanditHistory K n) := centeredContrast ν α δ h i j
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ 2*constC' K := by unfold constC'; positivity
  obtain ⟨hI1,hI2,_⟩ := centeredContrast_integrable_stats (n := n) α δ hα ν hν hij 0
  have E (h : BanditHistory K n) : |ateEstimate α δ h n i j-ate ν i j| = (1/(n:ℝ))*|X h| := by
    have J : ateEstimate α δ h n i j-ate ν i j = (1/(n:ℝ))*X h := by
      dsimp [X,centeredContrast,ateEstimate]
      field_simp [hn0.ne']
    rw [J,abs_mul,abs_of_pos (one_div_pos.mpr hn0)]
  constructor
  · simpa only [E] using hI1.const_mul (1/(n:ℝ))
  · unfold estimationError
    simp_rw [E]
    calc
      (∫ h, (1/(n:ℝ))*|X h| ∂μ) = (1/(n:ℝ))*(∫ h, |X h| ∂μ) :=
        integral_const_mul _ _
      _ ≤ (1/(n:ℝ))*Real.sqrt ((n:ℝ)*((2*constC' K)*(n:ℝ)^α)) :=
        mul_le_mul_of_nonneg_left ((integral_abs_le_sqrt_second X hI1 hI2).trans
          (Real.sqrt_le_sqrt (exp3eg_path_second_moment α δ hα ν hν hij n n le_rfl)))
          (one_div_nonneg.mpr hn0.le)
      _ = _ := expectedRate_normalize hn0 α _ hc

end BanditExpDesign

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

theorem exp3eg_path_mgf {K : ℕ} [NeZero K] (α δ : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (ν : StochasticBandit K) (hν : RewardsBounded ν)
    {i j : Fin K} (hij : i ≠ j) (N n : ℕ) (hn : n ≤ N)
    (lam : ℝ) (hsmall : ∀ u : ℝ, |u| ≤ exp3egBudget K*(N:ℝ)^α → |lam*u| ≤ 1) :
    (∫ h, Real.exp (lam*centeredContrast ν α δ h i j) ∂(banditMeasure ν (exp3eg K α δ hα) n)) ≤
      Real.exp ((n:ℝ)*(lam^2*((2*constC' K)*(N:ℝ)^α))) := by
  induction n with
  | zero => simp [centeredContrast,ipwEstimate,runState,initState]
  | succ n ih =>
    let π := exp3eg K α δ hα
    let V := (2*constC' K)*(N:ℝ)^α
    let X (m : ℕ) (h : BanditHistory K m) := Real.exp (lam*centeredContrast ν α δ h i j)
    have HI (m : ℕ) : Integrable (X m) (banditMeasure ν π m) :=
      (centeredContrast_integrable_stats (n := m) α δ hα ν hν hij lam).2.2
    have hC : ∀ᵐ h ∂(banditMeasure ν π n),
        (∫ z, Real.exp (lam*centeredStep ν α δ h i j z) ∂(banditStepKernel ν π n h)) ≤ Real.exp (lam^2*V) := by
      exact ae_of_all _ fun h => by
        let μ := banditStepKernel ν π n h
        let Z := centeredStep ν α δ h i j
        obtain ⟨hm,h1,h2,h3,_,_⟩ := step_centered_moment_bounds α δ hα ν hν h hij
        obtain ⟨hnorm,hvar⟩ := step_inc_bound_at_horizon α δ hα ν hν h
          (Nat.lt_of_succ_le hn) hij
        have hsmall' : ∀ᵐ z ∂μ, |lam*Z z| ≤ 1 := hnorm.mono fun z hz => hsmall _ hz
        have HIexp : Integrable (fun z => Real.exp (lam*Z z)) μ := by
          apply Integrable.of_bound (hm.const_mul lam).exp.aestronglyMeasurable (Real.exp 1)
          filter_upwards [hsmall'] with z hz
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans hz)
        exact AdaptiveDesignBridge.centeredStep_exp_le Z h1 h2 HIexp h3 hvar hsmall'
    have H := centeredContrast_succ_exp ν π α δ lam (lam^2*V) hij (HI n) (HI (n+1))
      (history_inner_integrable ν π (X (n+1)) (HI (n+1))) hC
    refine H.trans ?_
    have E := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (Real.exp_pos (lam^2*V)).le
    refine E.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    push_cast
    dsimp [V]
    ring

end BanditExpDesign

open Set MeasureTheory ProbabilityTheory BanditAlgorithm
namespace BanditExpDesign

theorem exp3eg_fixed_time {K n : ℕ} [NeZero K] (α δ : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (hδ : 0 < δ) (hδ' : δ < 2/Real.exp 1)
    (ν : StochasticBandit K) (hν : RewardsBounded ν) {i j : Fin K} (hij : i ≠ j) (hn : 1 ≤ n) :
    1-δ ≤ (banditMeasure ν (exp3eg K α δ hα) n).real
      {h | |ateEstimate α δ h n i j-ate ν i j| ≤
        4*(2+2*(K:ℝ)^2*(1+Real.exp 1^2))*Real.log (2/δ)/Real.sqrt ((n:ℝ)^(1-α))} := by
  let μ := banditMeasure ν (exp3eg K α δ hα) n
  let X (h : BanditHistory K n) := centeredContrast ν α δ h i j
  let D := exp3egBudget K
  let L := Real.log (2/δ)
  let V := (n:ℝ)*((2*constC' K)*(n:ℝ)^α)
  let B := 4*D*L/Real.sqrt ((n:ℝ)^(1-α))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hD1 : 1 ≤ D := exp3egBudget_one_le K
  have hD0 : 0 < D := by linarith
  have hV : V ≤ D*(n:ℝ)^(1+α) := by
    rw [Real.rpow_add hn0,Real.rpow_one]
    dsimp only [V,D,exp3egBudget]
    have E : 0 ≤ (n:ℝ)*(n:ℝ)^α := by positivity
    linarith only [mul_nonneg (by norm_num : (0:ℝ) ≤ 2) E, show
      (2+2*constC' K)*((n:ℝ)*(n:ℝ)^α)-(n:ℝ)*((2*constC' K)*(n:ℝ)^α) =
        2*((n:ℝ)*(n:ℝ)^α) by ring]
  obtain ⟨lam,hlam,hsmall,hv,hrate⟩ :=
    AdaptiveDesignBridge.fixedHorizon_rate_scale hn1 hα.2 hD1 hV
  have hsmall' : ∀ u : ℝ, |u| ≤ D*(n:ℝ)^α → |(-lam)*u| ≤ 1 := fun u hu => by
    rw [neg_mul,abs_neg]
    exact hsmall u hu
  have HM : mgf X μ lam ≤ Real.exp 1 := by
    refine (exp3eg_path_mgf α δ hα ν hν hij n n le_rfl lam hsmall).trans ?_
    apply Real.exp_le_exp.mpr
    convert hv using 1 <;> (dsimp [V]; ring)
  have HN : mgf (-X) μ lam ≤ Real.exp 1 := by
    have H := exp3eg_path_mgf α δ hα ν hν hij n n le_rfl (-lam) hsmall'
    unfold mgf
    simp only [Pi.neg_apply,mul_neg,← neg_mul]
    refine H.trans (Real.exp_le_exp.mpr ?_)
    convert hv using 1 <;> (dsimp [V]; ring)
  have HI := (centeredContrast_integrable_stats (n := n) α δ hα ν hν hij lam).2.2
  have HIN : Integrable (fun h => Real.exp (lam*(-X) h)) μ := by
    simpa only [X,Pi.neg_apply,mul_neg,← neg_mul] using
      (centeredContrast_integrable_stats (n := n) α δ hα ν hν hij (-lam)).2.2
  have rate : lam*((n:ℝ)*B) = 4*L := by
    dsimp only [B]
    calc
      _ = 4*D*L*(lam*(n:ℝ)/Real.sqrt ((n:ℝ)^(1-α))) := by ring
      _ = _ := by rw [hrate]; field_simp [hD0.ne']
  let T := (n:ℝ)*B
  have hδr : 0 < 2/δ := by positivity
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le hδr).mpr
    exact (le_div_iff₀ hδ).mpr (by
      have U := (lt_div_iff₀ (Real.exp_pos 1)).mp hδ'
      linarith only [U,mul_comm (Real.exp 1) δ])
  have Hbudget : 2*Real.exp (1-4*L) ≤ δ := by
    refine le_trans ?_ (AdaptiveDesignBridge.fixedHorizon_exp_budget hδ hδ'.le)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have P : μ.real {h | T ≤ X h} ≤ Real.exp (1-4*L) := by
    refine (measure_ge_le_exp_mul_mgf (X := X) T hlam.le HI).trans ?_
    refine (mul_le_mul_of_nonneg_left HM (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    change lam*T = 4*L at rate
    linarith only [rate,show -lam*T=-(lam*T) by ring]
  have Q : μ.real {h | T ≤ -X h} ≤ Real.exp (1-4*L) := by
    refine (measure_ge_le_exp_mul_mgf (X := -X) T hlam.le HIN).trans ?_
    refine (mul_le_mul_of_nonneg_left HN (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    change lam*T = 4*L at rate
    linarith only [rate,show -lam*T=-(lam*T) by ring]
  have hX : Measurable X := measurable_centeredContrast ν α δ i j
  let good := {h : BanditHistory K n | |ateEstimate α δ h n i j-ate ν i j| ≤ B}
  have conv (h : BanditHistory K n) : ateEstimate α δ h n i j-ate ν i j = (1/(n:ℝ))*X h := by
    dsimp [X,centeredContrast,ateEstimate]
    field_simp [hn0.ne']
  have goodM : MeasurableSet good := by
    have hMeas : Measurable fun h : BanditHistory K n => ateEstimate α δ h n i j-ate ν i j := by
      simp_rw [conv]
      exact hX.const_mul _
    exact measurableSet_le hMeas.abs measurable_const
  have bad : μ.real goodᶜ ≤ δ := by
    have H : goodᶜ ⊆ {h | T ≤ X h} ∪ {h | T ≤ -X h} := by
      intro h hh
      have H : ¬|ateEstimate α δ h n i j-ate ν i j| ≤ B := hh
      rw [conv h,abs_mul,abs_of_pos (one_div_pos.mpr hn0),one_div_mul_eq_div] at H
      have K' : T ≤ |X h| := by
        exact (lt_div_iff₀ hn0).mp (lt_of_not_ge H) |>.le.trans_eq' (mul_comm _ _)
      by_cases hx : 0 ≤ X h
      · exact Or.inl (by change T ≤ X h; simpa only [abs_of_nonneg hx] using K')
      · exact Or.inr (by change T ≤ -X h; simpa only [abs_of_neg (lt_of_not_ge hx)] using K')
    refine (measureReal_mono H).trans ((measureReal_union_le _ _).trans ?_)
    simpa only [two_mul] using (add_le_add P Q).trans (by simpa only [two_mul] using Hbudget)
  rw [measureReal_compl goodM] at bad
  have F : 1-δ ≤ μ.real good := by
    simp at bad
    linarith
  simpa only [good,B,D,L,exp3egBudget,constC',mul_assoc] using F

end BanditExpDesign

open BanditExpDesign BanditAlgorithm MeasureTheory ProbabilityTheory

theorem solution {K : ℕ} [NeZero K] (hK : 2 ≤ K) :
    (∀ (α δ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1), 0 < δ → δ < 2 / Real.exp 1 →
      ∀ ν : StochasticBandit K, RewardsBounded ν → ∀ i j : Fin K, i ≠ j →
        ∀ t : ℕ, 1 ≤ t →
          1 - δ ≤ (banditMeasure ν (exp3eg K α δ hα) t).real
            {h | |ateEstimate α δ h t i j - ate ν i j| ≤
              4 * (2 + 2 * (K : ℝ) ^ 2 * (1 + Real.exp 1 ^ 2)) * Real.log (2 / δ) /
                Real.sqrt ((t : ℝ) ^ (1 - α))}) ∧
    (∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1),
      ∀ ν : StochasticBandit K, RewardsBounded ν → ∀ i j : Fin K, i < j →
        Integrable (fun h => |ateEstimate α (1 / (2 * (n : ℝ) ^ 2)) h n i j - ate ν i j|)
            (banditMeasure ν (exp3eg K α (1 / (2 * (n : ℝ) ^ 2)) hα) n) ∧
          estimationError ν (exp3eg K α (1 / (2 * (n : ℝ) ^ 2)) hα) n
              (fun h => ateEstimate α (1 / (2 * (n : ℝ) ^ 2)) h n i j) i j ≤
            c / Real.sqrt ((n : ℝ) ^ (1 - α))) := by
  constructor
  · intro α δ hα hδ hδ' ν hν i j hij t ht
    exact exp3eg_fixed_time α δ hα hδ hδ' ν hν hij ht
  · refine ⟨Real.sqrt (2*constC' K),?_⟩
    intro n hn α hα ν hν i j hij
    exact exp3eg_expected_error α (1/(2*(n:ℝ)^2)) hα ν hν hij.ne hn

#print axioms solution
