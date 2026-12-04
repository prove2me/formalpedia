-- Prove2me | solution 1 for levyTrichotomyThroughNormalizedJumpModelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:33:05.125155+00:00
-- url     : https://prove2.me/submissions/6e15c581-a12f-4c4d-8537-ffeedba8cd5f

import Theorems.hex_de.hex_e5.Thm_poissonClockNormalizedGrowthTransferV2
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped NNReal Topology
set_option autoImplicit false

private noncomputable def qt (q : Rat) : NNReal := Real.toNNReal (q:Real)

private theorem rat_upper_bound
    (x : NNReal → Real)
    (hx : ∀ t, ContinuousWithinAt x (Ici t) t)
    (T : NNReal) (B : Real)
    (h : ∀ q, T ≤ qt q → x (qt q) ≤ B) :
    ∀ t, T ≤ t → x t ≤ B := by
  intro t ht
  obtain ⟨u,_,hu,hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto (t:Real)
  have hU (n : Nat) : t ≤ qt (u n) := by
    apply NNReal.coe_le_coe.mp
    exact (hu n).le.trans (Real.le_coe_toNNReal _)
  have h1 : Tendsto (fun n => qt (u n)) atTop (nhds t) := by
    have H := (continuous_real_toNNReal.continuousAt : ContinuousAt Real.toNNReal (t:Real)).tendsto.comp hlim
    simpa [qt,Function.comp_def,Real.toNNReal_coe] using H
  have h2 : Tendsto (fun n => qt (u n)) atTop (nhdsWithin t (Ici t)) :=
    tendsto_nhdsWithin_iff.2 ⟨h1,Eventually.of_forall hU⟩
  apply le_of_tendsto ((hx t).tendsto.comp h2)
  exact Eventually.of_forall fun n => h (u n) (ht.trans (hU n))

private theorem rightContinuousDriftAndOscillationTransferByLaw
    {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) (Q : Measure Xi) (X : NNReal → Omega → Real) (Y : NNReal → Xi → Real)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXrc : ∀ᵐ w ∂ P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hYrc : ∀ᵐ w ∂ Q, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hlaw : P.map (fun w t => X t w) = Q.map (fun w t => Y t w)) :
    (DriftsToNegInfinity P X ↔ DriftsToNegInfinity Q Y) ∧
    (DriftsToPosInfinity P X ↔ DriftsToPosInfinity Q Y) ∧
    (OscillatesAtInfinity P X ↔ OscillatesAtInfinity Q Y) := by
  classical
  let down (x : NNReal → Real) : Prop :=
    ∀ B : Nat, ∃ T : Nat, ∀ q : Rat, (T:NNReal) ≤ qt q → x (qt q) ≤ -(B:Real)
  let up (x : NNReal → Real) : Prop :=
    ∀ B : Nat, ∃ T : Nat, ∀ q : Rat, (T:NNReal) ≤ qt q → (B:Real) ≤ x (qt q)
  let osc (x : NNReal → Real) : Prop :=
    (∀ B T : Nat, ∃ q : Rat, (T:NNReal) ≤ qt q ∧ (B:Real) < x (qt q)) ∧
    (∀ B T : Nat, ∃ q : Rat, (T:NNReal) ≤ qt q ∧ x (qt q) < -(B:Real))
  have hmD : MeasurableSet {x | down x} := by
    unfold down
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    refine MeasurableSet.iInter fun B => MeasurableSet.iUnion fun T => MeasurableSet.iInter fun q => ?_
    by_cases h : (T:NNReal) ≤ qt q
    · simpa [h] using measurableSet_le (measurable_pi_apply (qt q)) (measurable_const (a := -(B:Real)))
    · simp [h]
  have hmU : MeasurableSet {x | up x} := by
    unfold up
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    refine MeasurableSet.iInter fun B => MeasurableSet.iUnion fun T => MeasurableSet.iInter fun q => ?_
    by_cases h : (T:NNReal) ≤ qt q
    · simpa [h] using measurableSet_le (measurable_const (a := (B:Real))) (measurable_pi_apply (qt q))
    · simp [h]
  have hmO₁ : MeasurableSet {x : NNReal → Real |
      ∀ B T : Nat, ∃ q : Rat, (T:NNReal) ≤ qt q ∧ (B:Real) < x (qt q)} := by
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    refine MeasurableSet.iInter fun B => MeasurableSet.iInter fun T => MeasurableSet.iUnion fun q => ?_
    by_cases h : (T:NNReal) ≤ qt q
    · simpa [h] using measurableSet_lt (measurable_const (a := (B:Real))) (measurable_pi_apply (qt q))
    · simp [h]
  have hmO₂ : MeasurableSet {x : NNReal → Real |
      ∀ B T : Nat, ∃ q : Rat, (T:NNReal) ≤ qt q ∧ x (qt q) < -(B:Real)} := by
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    refine MeasurableSet.iInter fun B => MeasurableSet.iInter fun T => MeasurableSet.iUnion fun q => ?_
    by_cases h : (T:NNReal) ≤ qt q
    · simpa [h] using measurableSet_lt (measurable_pi_apply (qt q)) (measurable_const (a := -(B:Real)))
    · simp [h]
  have hmO : MeasurableSet {x | osc x} := hmO₁.inter hmO₂
  have hD (x : NNReal → Real) (hx : ∀ t, ContinuousWithinAt x (Ici t) t) :
      down x ↔ Tendsto x atTop atBot := by
    constructor
    · intro hd
      refine tendsto_atBot.2 fun b => ?_
      obtain ⟨B,hB⟩ := exists_nat_gt (-b)
      obtain ⟨T,hT⟩ := hd B
      exact (eventually_ge_atTop (T:NNReal)).mono fun t ht =>
        (rat_upper_bound x hx T (-B) hT t ht).trans (by linarith)
    · intro h B
      obtain ⟨t,ht⟩ := eventually_atTop.1 (tendsto_atBot.1 h (-(B:Real)))
      obtain ⟨T,hT⟩ := exists_nat_gt t
      exact ⟨T,fun q hq => ht _ (hT.le.trans hq)⟩
  have hU (x : NNReal → Real) (hx : ∀ t, ContinuousWithinAt x (Ici t) t) :
      up x ↔ Tendsto x atTop atTop := by
    constructor
    · intro hd
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨B,hB⟩ := exists_nat_gt b
      obtain ⟨T,hT⟩ := hd B
      have hNeg := rat_upper_bound (fun t => -x t) (fun t => (hx t).neg)
        (T:NNReal) (-(B:Real)) (fun q hq => neg_le_neg (hT q hq))
      exact (eventually_ge_atTop (T:NNReal)).mono fun t ht => by
        have he := hNeg t ht
        linarith
    · intro h B
      obtain ⟨t,ht⟩ := eventually_atTop.1 (tendsto_atTop.1 h (B:Real))
      obtain ⟨T,hT⟩ := exists_nat_gt t
      exact ⟨T,fun q hq => ht _ (hT.le.trans hq)⟩
  have hO (x : NNReal → Real) (hx : ∀ t, ContinuousWithinAt x (Ici t) t) :
      osc x ↔ ((∀ (M : Real) (T : NNReal), ∃ t : NNReal, T ≤ t ∧ M ≤ x t) ∧
        (∀ (M : Real) (T : NNReal), ∃ t : NNReal, T ≤ t ∧ x t ≤ -M)) := by
    constructor
    · intro h
      constructor <;> intro M T <;> obtain ⟨B,hB⟩ := exists_nat_gt M <;> obtain ⟨N,hN⟩ := exists_nat_gt T
      · obtain ⟨q,hq,hl⟩ := h.1 B N
        exact ⟨qt q,hN.le.trans hq,by linarith⟩
      · obtain ⟨q,hq,hl⟩ := h.2 B N
        exact ⟨qt q,hN.le.trans hq,by linarith⟩
    · intro h
      constructor
      · intro B T
        by_contra! he
        obtain ⟨t,ht,hbt⟩ := h.1 ((B:Real)+1) T
        have hn := rat_upper_bound x hx (T:NNReal) (B:Real) he t ht
        linarith
      · intro B T
        by_contra! he
        obtain ⟨t,ht,hbt⟩ := h.2 ((B:Real)+1) T
        have hn := rat_upper_bound (fun t => -x t) (fun t => (hx t).neg)
          (T:NNReal) (B:Real) (fun q hq => by have hh := he q hq; linarith) t ht
        linarith
  have transfer (f : (NNReal → Real) → Prop) (hf : MeasurableSet {x | f x}) :
      (∀ᵐ w ∂ P, f (fun t => X t w)) ↔ ∀ᵐ w ∂ Q, f (fun t => Y t w) := by
    rw [← ae_map_iff (measurable_pi_iff.2 hX).aemeasurable hf,
      ← ae_map_iff (measurable_pi_iff.2 hY).aemeasurable hf, hlaw]
  have hEA (f : (NNReal → Real) → Prop) (hf : MeasurableSet {x | f x})
      (prop : (NNReal → Real) → Prop)
      (he : ∀ x, (∀ t, ContinuousWithinAt x (Ici t) t) → (f x ↔ prop x)) :
      (∀ᵐ w ∂ P, prop (fun t => X t w)) ↔ ∀ᵐ w ∂ Q, prop (fun t => Y t w) := by
    have h₁ : ∀ᵐ w ∂ P, f (fun t => X t w) ↔ prop (fun t => X t w) :=
      hXrc.mono fun w hrc => he _ hrc
    have h₂ : ∀ᵐ w ∂ Q, f (fun t => Y t w) ↔ prop (fun t => Y t w) :=
      hYrc.mono fun w hrc => he _ hrc
    exact (Filter.eventually_congr h₁).symm.trans ((transfer f hf).trans (Filter.eventually_congr h₂))
  exact ⟨hEA down hmD _ hD,hEA up hmU _ hU,hEA osc hmO _ hO⟩

open Filter
open scoped NNReal Topology
set_option autoImplicit false

private theorem normalizedGrowthImpliesRawContinuousTimeGrowth
    (x : NNReal → Real) :
    (Tendsto (fun t => x t/(t:Real)) atTop atBot → Tendsto x atTop atBot) ∧
    (Tendsto (fun t => x t/(t:Real)) atTop atTop → Tendsto x atTop atTop) ∧
    ((∀ b : Real, ∀ T : NNReal, ∃ t≥T, b < x t/(t:Real)) →
      ∀ b : Real, ∀ T : NNReal, ∃ t≥T, b < x t) := by
  constructor
  · intro h
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [(tendsto_atBot.1 h (min b 0)),eventually_ge_atTop (1:NNReal)] with t hmin ht
    have ht' : (1:Real) ≤ (t:Real) := by exact_mod_cast ht
    have ht0 : 0 < (t:Real) := by linarith
    have hx0 : x t/(t:Real) ≤ 0 := hmin.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonpos_left ht' hx0
    have hx : (x t/(t:Real)) * (t:Real) = x t := div_mul_cancel₀ _ ht0.ne'
    rw [hx,mul_one] at hmul
    exact hmul.trans (hmin.trans (min_le_left _ _))
  constructor
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_atTop.1 h (max b 0)),eventually_ge_atTop (1:NNReal)] with t hmax ht
    have ht' : (1:Real) ≤ (t:Real) := by exact_mod_cast ht
    have ht0 : 0 < (t:Real) := by linarith
    have hx0 : 0 ≤ x t/(t:Real) := (le_max_right _ _).trans hmax
    have hmul := mul_le_mul_of_nonneg_left ht' hx0
    have hx : (x t/(t:Real)) * (t:Real) = x t := div_mul_cancel₀ _ ht0.ne'
    rw [hx,mul_one] at hmul
    exact (le_max_left _ _).trans (hmax.trans hmul)
  · intro h b T
    obtain ⟨t,ht,htb⟩ := h (max b 0) (max T 1)
    have ht' : (1:Real) ≤ (t:Real) := by
      exact_mod_cast (le_max_right T (1:NNReal)).trans ht
    have ht0 : 0 < (t:Real) := by linarith
    have hx0 : 0 ≤ x t/(t:Real) := (le_max_right _ _).trans htb.le
    have hmul := mul_le_mul_of_nonneg_left ht' hx0
    have hx : (x t/(t:Real)) * (t:Real) = x t := div_mul_cancel₀ _ ht0.ne'
    rw [hx,mul_one] at hmul
    exact ⟨t,(le_max_left _ _).trans ht, (le_max_left _ _).trans_lt (htb.trans_le hmul)⟩

theorem solution
    {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) (Q : Measure Xi) (X : NNReal → Omega → Real) (Y : NNReal → Xi → Real)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXrc : ∀ᵐ w ∂ P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hYrc : ∀ᵐ w ∂ Q, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hLaw : P.map (fun w t => X t w) = Q.map (fun w t => Y t w))
    (A : Nat → Xi → Real) (hModel : ∀ᵐ w ∂ Q,
      ∃ (N : NNReal → Nat) (T : Nat → NNReal) (g r : NNReal → Real) (c K : Real),
        0<c ∧ Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧ (∀ n, N (T n) = n) ∧
        (∀ᶠ t in atTop, c ≤ g t) ∧ (∀ᶠ t in atTop, |r t| ≤ K) ∧
        ∀ t, Y t w/(t:Real) = g t * A (N t) w + r t) :
    ((∀ᵐ w ∂ Q, Tendsto (fun n => A n w) atTop atBot) → DriftsToNegInfinity P X) ∧
    ((∀ᵐ w ∂ Q, Tendsto (fun n => A n w) atTop atTop) → DriftsToPosInfinity P X) ∧
    ((∀ᵐ w ∂ Q, (∀ B : Real, ∀ k : Nat, ∃ n≥k, B < A n w) ∧
        (∀ B : Real, ∀ k : Nat, ∃ n≥k, A n w < B)) → OscillatesAtInfinity P X) := by
  have hLocal : ∀ᵐ w ∂ Q,
      (Tendsto (fun n => A n w) atTop atBot → Tendsto (fun t => Y t w) atTop atBot) ∧
      (Tendsto (fun n => A n w) atTop atTop → Tendsto (fun t => Y t w) atTop atTop) ∧
      (((∀ B : Real, ∀ k : Nat, ∃ n≥k, B < A n w) ∧
        (∀ B : Real, ∀ k : Nat, ∃ n≥k, A n w < B)) →
        (∀ M : Real, ∀ R : NNReal, ∃ t, R ≤ t ∧ M ≤ Y t w) ∧
        (∀ M : Real, ∀ R : NNReal, ∃ t, R ≤ t ∧ Y t w ≤ -M)) := by
    filter_upwards [hModel] with w hw
    obtain ⟨N,T,g,r,c,K,hc,hNT,hTT,hNTid,hg,hr,hpath⟩ := hw
    have hx := poissonClockNormalizedGrowthTransferV2 (fun n => A n w)
      N T g r c K hc hNT hTT hNTid hg hr
    have hnegR : ∀ᶠ t in atTop, |-r t| ≤ K := by simpa only [abs_neg] using hr
    have hy := poissonClockNormalizedGrowthTransferV2 (fun n => -A n w)
      N T g (fun t => -r t) c K hc hNT hTT hNTid hg hnegR
    have hnegpath (t : NNReal) : -Y t w/(t:Real) = g t * (-A (N t) w) + (-r t) := by
      rw [neg_div,hpath]
      ring
    have hxRaw := normalizedGrowthImpliesRawContinuousTimeGrowth (fun t => Y t w)
    have hyRaw := normalizedGrowthImpliesRawContinuousTimeGrowth (fun t => -Y t w)
    constructor
    · intro hh
      apply hxRaw.1
      simpa only [hpath] using hx.1 hh
    constructor
    · intro hh
      have hN : Tendsto (fun n => -A n w) atTop atBot := tendsto_neg_atBot_iff.mpr hh
      have hR : Tendsto (fun t => -Y t w) atTop atBot := hyRaw.1 (by
        simpa only [hnegpath] using hy.1 hN)
      exact tendsto_neg_atBot_iff.mp hR
    · rintro ⟨hup,hdown⟩
      have hup0 := (hx.2 hup)
      have hdown' (B : Real) (k : Nat) : ∃ n≥k, B < -A n w := by
        obtain ⟨n,hn,hb⟩ := hdown (-B) k
        exact ⟨n,hn,by linarith⟩
      have hdown0 := hy.2 hdown'
      have hup1 := hxRaw.2.2 (by simpa only [hpath] using hup0)
      have hdown1 := hyRaw.2.2 (by simpa only [hnegpath] using hdown0)
      constructor
      · intro M R
        obtain ⟨t,ht,hvt⟩ := hup1 M R
        exact ⟨t,ht,hvt.le⟩
      · intro M R
        obtain ⟨t,ht,hvt⟩ := hdown1 M R
        exact ⟨t,ht,by linarith⟩
  have hT := rightContinuousDriftAndOscillationTransferByLaw P Q X Y hX hY hXrc hYrc hLaw
  constructor
  · intro h
    apply hT.1.mpr
    filter_upwards [h,hLocal] with w hw hL
    exact hL.1 hw
  constructor
  · intro h
    apply hT.2.1.mpr
    filter_upwards [h,hLocal] with w hw hL
    exact hL.2.1 hw
  · intro h
    apply hT.2.2.mpr
    filter_upwards [h,hLocal] with w hw hL
    exact hL.2.2 hw

