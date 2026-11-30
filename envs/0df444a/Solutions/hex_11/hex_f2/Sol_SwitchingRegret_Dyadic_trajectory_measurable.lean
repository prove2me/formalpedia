-- Prove2me | solution 1 for SwitchingRegret.Dyadic.trajectory_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:47.923628+00:00
-- url     : https://prove2.me/submissions/c43e0b61-12aa-438f-bd72-d02538ad4d0e

import Theorems.hex_95.hex_1c.Thm_SwitchingRegret_Dyadic_sample_spec

open MeasureTheory

namespace SwitchingRegret.Dyadic.Meas1
open SwitchingRegret.Dyadic

variable {K T : ℕ} {Θ : Type*} [MeasurableSpace Θ]

lemma meas_eval {ι β : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace β] {f : Θ → ι → β} (hf : ∀ i, Measurable fun θ => f θ i)
    {I : Θ → ι} (hI : Measurable I) : Measurable fun θ => f θ (I θ) :=
  (measurable_from_prod_countable_left (f := fun p : Θ × ι => f p.1 p.2) (fun i => hf i)).comp
    (measurable_id.prodMk hI)

lemma meas_sum_mem {ι : Type*} [Fintype ι] {A : Θ → Finset ι}
    (hA : ∀ J, MeasurableSet {θ | J ∈ A θ}) {g : ι → Θ → ℝ} (hg : ∀ J, Measurable (g J)) :
    Measurable fun θ => ∑ J ∈ A θ, g J θ := by
  classical
  have : (fun θ => ∑ J ∈ A θ, g J θ) = fun θ => ∑ J, if J ∈ A θ then g J θ else 0 := by
    funext θ
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [this]
  exact Finset.measurable_sum _ fun J _ => Measurable.ite (hA J) (hg J) measurable_const

lemma meas_bool {b : Θ → Bool} (h : MeasurableSet {θ | b θ = true}) : Measurable b := by
  refine measurable_to_countable' fun x => ?_
  cases x
  · have : b ⁻¹' {false} = {θ | b θ = true}ᶜ := by ext θ; simp
    rw [this]; exact h.compl
  · exact h

structure MState (S : Θ → State K T) : Prop where
  epoch : Measurable fun θ => (S θ).epoch
  credit : Measurable fun θ => (S θ).credit
  q : ∀ i, Measurable fun θ => (S θ).q i
  active : ∀ J, MeasurableSet {θ | J ∈ (S θ).active}
  x : ∀ J i, Measurable fun θ => (S θ).x J i
  rates : ∀ J, Measurable fun θ => (S θ).rates J

lemma mstate_const (s : State K T) : MState (fun _ : Θ => s) where
  epoch := measurable_const
  credit := measurable_const
  q _ := measurable_const
  active _ := MeasurableSet.const _
  x _ _ := measurable_const
  rates _ := measurable_const

lemma meas_eta {E : Θ → ℕ} (hE : Measurable E) : Measurable fun θ => eta K T (E θ) :=
  (measurable_of_countable (fun e => eta K T e)).comp hE

lemma mstate_launch {S : Θ → State K T} (hS : MState S) (t : ℕ) {xi : Θ → EpochSeed T}
    (hxi : ∀ k, Measurable fun θ => xi θ k) : MState (fun θ => launch (S θ) t (xi θ)) where
  epoch := hS.epoch
  credit := hS.credit
  q := hS.q
  active J := by
    by_cases h : J ∈ (dyadics T).filter fun J => first J = t
    · have : {θ | J ∈ (launch (S θ) t (xi θ)).active} = Set.univ := by
        ext θ; simp only [launch, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact Or.inr h
      rw [this]; exact MeasurableSet.univ
    · have : {θ | J ∈ (launch (S θ) t (xi θ)).active} = {θ | J ∈ (S θ).active} := by
        ext θ; simp only [launch, Finset.mem_union, Set.mem_ofPred_eq]
        exact ⟨fun h' => h'.resolve_right h, Or.inl⟩
      rw [this]; exact hS.active J
  x J i := by
    by_cases h : J ∈ (dyadics T).filter fun J => first J = t
    · simp only [launch, h, if_true]; exact measurable_const
    · simp only [launch, h, if_false]; exact hS.x J i
  rates J := by
    by_cases h : J ∈ (dyadics T).filter fun J => first J = t
    · simp only [launch, h, if_true, intervalRate, rateSeed]
      exact (measurable_const.mul (meas_eta hS.epoch)).div (hxi _)
    · simp only [launch, h, if_false]; exact hS.rates J


lemma meas_mainRound {xi : Θ → EpochSeed T} (hxi : ∀ k, Measurable fun θ => xi θ k) (t : ℕ) :
    Measurable fun θ => mainRound (xi θ) t := by
  apply meas_bool
  have : {θ | mainRound (xi θ) t = true} = {θ | xi θ (.inl (timeKey T t)) < 1 / 2} := by
    ext θ; simp [mainRound]
  rw [this]; exact measurableSet_lt (hxi _) measurable_const

lemma choose_meas [NeZero K] {S : Θ → State K T} (hS : MState S) (t : ℕ) {xi : Θ → EpochSeed T}
    (hxi : ∀ k, Measurable fun θ => xi θ k) :
    MState (fun θ => (choose (S θ) t (xi θ)).state) ∧
      Measurable (fun θ => (choose (S θ) t (xi θ)).main) ∧
      (∀ i, Measurable fun θ => (choose (S θ) t (xi θ)).p i) ∧
      Measurable (fun θ => (choose (S θ) t (xi θ)).arm) := by
  have hL := mstate_launch hS t hxi
  have hb := meas_mainRound hxi t
  have hbset : MeasurableSet {θ | mainRound (xi θ) t = true} := hb (measurableSet_singleton true)
  have hp : ∀ i, Measurable fun θ => (choose (S θ) t (xi θ)).p i := by
    intro i
    simp only [choose, ite_apply]
    refine Measurable.ite hbset (hL.q i) ?_
    refine ((measurable_const.sub (measurable_const.mul
      (meas_sum_mem hL.active fun J => ?_))).mul (hL.q i)).add
      (measurable_const.mul (meas_sum_mem hL.active fun J => hL.x J i))
    exact Finset.measurable_sum _ fun k _ => hL.x J k
  refine ⟨hL, hb, hp, ?_⟩
  have hu : Measurable fun θ => (if mainRound (xi θ) t then mainSeed (xi θ) t
      else chalSeed (xi θ) t) :=
    Measurable.ite hbset (hxi _) (hxi _)
  have := (sample_spec (K := K)).1.comp ((measurable_pi_lambda _ hp).prodMk hu)
  exact this


lemma meas_expUpdate {ι : Type*} [Fintype ι] {x y : Θ → ι → ℝ} {r : Θ → ℝ}
    (hx : ∀ i, Measurable fun θ => x θ i) (hy : ∀ i, Measurable fun θ => y θ i)
    (hr : Measurable r) (i : ι) : Measurable fun θ => expUpdate (x θ) (y θ) (r θ) i := by
  simp only [expUpdate]
  refine ((hx i).mul (Real.measurable_exp.comp (hr.neg.mul (hy i)))).div ?_
  exact Finset.measurable_sum _ fun k _ => (hx k).mul (Real.measurable_exp.comp (hr.neg.mul (hy k)))

lemma meas_eq_arm [NeZero K] {a : Θ → Fin K} (ha : Measurable a) (i : Fin K) :
    MeasurableSet {θ | i = a θ} := by
  have : {θ | i = a θ} = a ⁻¹' {i} := by ext θ; simp [eq_comm]
  rw [this]; exact ha (measurableSet_singleton i)

lemma update_meas [NeZero K] (restart : Bool) (t' : ℕ) {c : Θ → Choice K T}
    (hcS : MState (fun θ => (c θ).state)) (hmain : Measurable fun θ => (c θ).main)
    (hp : ∀ i, Measurable fun θ => (c θ).p i) (harm : Measurable fun θ => (c θ).arm)
    {obs : Θ → ℝ} (hobs : Measurable obs) :
    MState (fun θ => update restart t' (c θ) (obs θ)) := by
  have hmset : MeasurableSet {θ | (c θ).main = true} := hmain (measurableSet_singleton true)
  have hqa : Measurable fun θ => (c θ).state.q (c θ).arm := meas_eval hcS.q harm
  have hpa : Measurable fun θ => (c θ).p (c θ).arm := meas_eval hp harm
  have hcs : Measurable fun θ => creditSample (c θ) (obs θ) := by
    simp only [creditSample]
    exact Measurable.ite hmset measurable_const (hobs.mul ((hqa.div hpa).sub measurable_const))
  have hnc : Measurable fun θ => (c θ).state.credit + creditSample (c θ) (obs θ) :=
    hcS.credit.add hcs
  have heta : Measurable fun θ => eta K T (c θ).state.epoch := meas_eta hcS.epoch
  have hcond : MeasurableSet {θ | restart = true ∧
      4 * (K : ℝ) * T * eta K T (c θ).state.epoch ≤
        (c θ).state.credit + creditSample (c θ) (obs θ) ∧ t' < T} := by
    have : {θ | restart = true ∧
      4 * (K : ℝ) * T * eta K T (c θ).state.epoch ≤
        (c θ).state.credit + creditSample (c θ) (obs θ) ∧ t' < T} =
        {_θ | restart = true} ∩ ({θ | 4 * (K : ℝ) * T * eta K T (c θ).state.epoch ≤
        (c θ).state.credit + creditSample (c θ) (obs θ)} ∩ {_θ | t' < T}) := rfl
    rw [this]
    exact (MeasurableSet.const _).inter
      ((measurableSet_le (measurable_const.mul heta) hnc).inter (MeasurableSet.const _))
  have hme : ∀ i, Measurable fun θ => mainEstimate (c θ) (obs θ) i := by
    intro i
    simp only [mainEstimate]
    exact Measurable.ite (meas_eq_arm harm i) ((measurable_const.mul hobs).div hqa)
      measurable_const
  have hest : ∀ J i, Measurable fun θ => estimate (c θ) (obs θ) J i := by
    intro J i
    simp only [estimate]
    exact Measurable.ite (meas_eq_arm harm i) (hobs.div (hpa.add (hcS.rates J)))
      measurable_const
  constructor
  · simp only [update, apply_ite State.epoch]
    refine Measurable.ite hcond ?_ hcS.epoch
    simp only [initial]
    exact (measurable_of_countable (· + 1)).comp hcS.epoch
  · simp only [update, apply_ite State.credit]
    refine Measurable.ite hcond ?_ hnc
    simp only [initial]; exact measurable_const
  · intro i
    simp only [update, apply_ite State.q, ite_apply]
    refine Measurable.ite hcond ?_ (Measurable.ite hmset ?_ (hcS.q i))
    · simp only [initial]; exact measurable_const
    · simp only [mainUpdate]
      exact (measurable_const.mul (meas_expUpdate hcS.q hme heta i)).add measurable_const
  · intro J
    have : {θ | J ∈ (update restart t' (c θ) (obs θ)).active} =
        {θ | restart = true ∧
          4 * (K : ℝ) * T * eta K T (c θ).state.epoch ≤
            (c θ).state.credit + creditSample (c θ) (obs θ) ∧ t' < T}ᶜ ∩
          ({θ | J ∈ (c θ).state.active} ∩ {_θ | last J ≠ t'}) := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, update]
      split_ifs with h <;> simp [initial, h]
    rw [this]
    exact hcond.compl.inter ((hcS.active J).inter (MeasurableSet.const _))
  · intro J i
    simp only [update, apply_ite State.x, ite_apply]
    refine Measurable.ite hcond ?_ (Measurable.ite hmset (hcS.x J i)
      (Measurable.ite (hcS.active J) ?_ (hcS.x J i)))
    · simp only [initial]; exact measurable_const
    · simp only [intervalUpdate]
      refine meas_expUpdate (fun a => ?_) (fun a => ?_) (hcS.rates J) (some i)
      · cases a with
        | none =>
          simp only [complete, mass]
          exact measurable_const.sub (Finset.measurable_sum _ fun k _ => hcS.x J k)
        | some k => simp only [complete]; exact hcS.x J k
      · cases a with
        | none =>
          simp only [dot]
          exact Finset.measurable_sum _ fun k _ => (hcS.q k).mul (hest J k)
        | some k => exact hest J k
  · intro J
    simp only [update, apply_ite State.rates, ite_apply]
    refine Measurable.ite hcond ?_ (hcS.rates J)
    simp only [initial]; exact measurable_const

lemma stateAfter_succ' [NeZero K] (ell : LossTable K) (seeds : ℕ → EpochSeed T) (restart : Bool)
    (tau j n : ℕ) :
    stateAfter ell seeds restart tau j (n + 1) =
      if n + 1 < tau then stateAfter ell seeds restart tau j n else
        update restart (n + 1)
          (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch))
          (ell (n + 1) (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch)).arm) := rfl

lemma stateAfter_meas [NeZero K] (ell : LossTable K) (seeds : Θ → ℕ → EpochSeed T)
    (hs : ∀ e (k : SeedKey T), Measurable fun θ => seeds θ e k) (restart : Bool) (tau j : ℕ) :
    ∀ n, MState (fun θ => stateAfter ell (seeds θ) restart tau j n)
  | 0 => mstate_const (initial K T j)
  | n + 1 => by
    have ih := stateAfter_meas ell seeds hs restart tau j n
    have hxi : ∀ k, Measurable fun θ =>
        seeds θ (stateAfter ell (seeds θ) restart tau j n).epoch k :=
      fun k => meas_eval (f := fun θ e => seeds θ e k) (fun e => hs e k) ih.epoch
    obtain ⟨hcS, hm, hp, ha⟩ := choose_meas ih (n + 1) hxi
    simp only [stateAfter_succ']
    by_cases h : n + 1 < tau
    · simp only [h, if_true]; exact ih
    · simp only [h, if_false]
      exact update_meas restart (n + 1) hcS hm hp ha
        ((measurable_of_countable (ell (n + 1))).comp ha)

end SwitchingRegret.Dyadic.Meas1

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.Meas1

theorem solution {K T : ℕ} [NeZero K] {Θ : Type*} [MeasurableSpace Θ]
    (ell : LossTable K) (seeds : Θ → ℕ → EpochSeed T)
    (hs : ∀ e (k : SeedKey T), Measurable fun θ => seeds θ e k)
    (restart : Bool) (tau j t : ℕ) :
    let c := fun θ => trajectory ell (seeds θ) restart tau j t
    (∀ i, Measurable fun θ => (c θ).p i) ∧ (∀ i, Measurable fun θ => (c θ).state.q i) ∧
      (∀ J i, Measurable fun θ => (c θ).state.x J i) ∧
      (∀ J, Measurable fun θ => (c θ).state.rates J) ∧
      Measurable (fun θ => (c θ).state.credit) ∧ Measurable (fun θ => (c θ).arm) ∧
      Measurable (fun θ => (c θ).main) ∧ Measurable (fun θ => (c θ).state.epoch) ∧
      (∀ J, MeasurableSet {θ | J ∈ (c θ).state.active}) := by
  intro c
  have ih := stateAfter_meas ell seeds hs restart tau j (t - 1)
  have hxi : ∀ k, Measurable fun θ =>
      seeds θ (stateAfter ell (seeds θ) restart tau j (t - 1)).epoch k :=
    fun k => meas_eval (f := fun θ e => seeds θ e k) (fun e => hs e k) ih.epoch
  obtain ⟨hcS, hm, hp, ha⟩ := choose_meas ih t hxi
  exact ⟨hp, hcS.q, hcS.x, hcS.rates, hcS.credit, ha, hm, hcS.epoch, hcS.active⟩
