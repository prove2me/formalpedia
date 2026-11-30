-- Prove2me | Definitions.hex_ef.hex_67.Def_HCLS_A2
-- name    : HCLS_A2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:08:42.485127+00:00
-- url     : https://prove2.me/theorems/ef6739c1-81de-47c4-b558-edc8835cabee
-- title:
--   HCLS library A2: coin-tree semantics and compiler simulation
-- statement:
--   Library unit A2 for the hard-core local sampler: walks of coin trees under fair bits, expectation and monotonicity rules for structured programs (including Park induction for loops), and the simulation theorem relating the compiled machine run to the tree semantics, giving the output law, measurability and expected work of the top-level program.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_6d.hex_89.Def_HCLS_A1

section
namespace HCLS
open HardCoreLocalSampling.Local MeasureTheory

def ctx_cons (b : Bool) (ω : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => ω n

@[simp] lemma ctx_cons_zero (b : Bool) (ω : ℕ → Bool) : ctx_cons b ω 0 = b := rfl
@[simp] lemma ctx_cons_succ (b : Bool) (ω : ℕ → Bool) (n : ℕ) : ctx_cons b ω (n + 1) = ω n := rfl

lemma ctx_measurable_cons (b : Bool) : Measurable (ctx_cons b) := by
  refine measurable_pi_lambda _ (fun n => ?_)
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

lemma ctx_measurable_of_dep {β : Type*} [MeasurableSpace β] (F : (ℕ → Bool) → β) (K : ℕ)
    (hF : ∀ ω ω' : ℕ → Bool, (∀ j < K, ω j = ω' j) → F ω = F ω') : Measurable F := by
  let ext : (Fin K → Bool) → (ℕ → Bool) := fun v j => if h : j < K then v ⟨j, h⟩ else false
  have hr : Measurable (fun ω : ℕ → Bool => fun i : Fin K => ω i) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hFeq : F = (F ∘ ext) ∘ (fun ω : ℕ → Bool => fun i : Fin K => ω i) := by
    funext ω
    simp only [Function.comp]
    apply hF
    intro j hj
    simp [ext, hj]
  rw [hFeq]
  exact (measurable_of_countable _).comp hr

open Classical in
lemma ctx_fairBitLaw_apply (s : Set Bool) :
    fairBitLaw s = 2⁻¹ * (if true ∈ s then 1 else 0) + 2⁻¹ * (if false ∈ s then 1 else 0) := by
  unfold fairBitLaw
  rw [PMF.toMeasure_apply_fintype]
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Set.indicator_apply]
  simp

open Classical in
lemma ctx_preimage_cons_pi (b : Bool) (n : ℕ) (t : ℕ → Set Bool) :
    ctx_cons b ⁻¹' Set.pi (↑(Finset.range (n + 1))) t =
      if b ∈ t 0 then Set.pi (↑(Finset.range n)) (fun k => t (k + 1)) else ∅ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  split_ifs with hb
  · simp only [Set.mem_pi, Set.mem_Iio]
    constructor
    · intro h k hk; exact h (k + 1) (by omega)
    · intro h k hk
      cases k with
      | zero => exact hb
      | succ k => exact h k (by omega)
  · simp only [Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, by omega, hb⟩

open Classical in
lemma ctx_fair_split : fairMeasure =
    (2⁻¹ : ENNReal) • fairMeasure.map (ctx_cons true) +
      (2⁻¹ : ENNReal) • fairMeasure.map (ctx_cons false) := by
  symm
  unfold fairMeasure
  apply Measure.eq_infinitePi
  have key : ∀ (n : ℕ) (t : ℕ → Set Bool), (∀ i, MeasurableSet (t i)) →
      ((2⁻¹ : ENNReal) • (Measure.infinitePi fun _ : ℕ => fairBitLaw).map (ctx_cons true) +
        (2⁻¹ : ENNReal) • (Measure.infinitePi fun _ : ℕ => fairBitLaw).map (ctx_cons false))
        (Set.pi (↑(Finset.range n)) t) = ∏ i ∈ Finset.range n, fairBitLaw (t i) := by
    intro n t ht
    have hpi : ∀ m (s : ℕ → Set Bool), (∀ i, MeasurableSet (s i)) →
        MeasurableSet (Set.pi (↑(Finset.range m)) s) :=
      fun m s hs => MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => hs i)
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply (ctx_measurable_cons true) (hpi n t ht),
      Measure.map_apply (ctx_measurable_cons false) (hpi n t ht)]
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.coe_empty, Set.empty_pi, Set.preimage_univ,
        measure_univ, smul_eq_mul, mul_one, Finset.prod_empty]
      exact ENNReal.inv_two_add_inv_two
    | succ n =>
      have hc := ctx_fairBitLaw_apply (t 0)
      have hP := Measure.infinitePi_pi (fun _ => fairBitLaw) (s := Finset.range n)
        (t := fun k => t (k + 1)) (fun i _ => ht (i + 1))
      rw [ctx_preimage_cons_pi, ctx_preimage_cons_pi, Finset.prod_range_succ', hc]
      split_ifs <;> simp only [hP, measure_empty, smul_eq_mul] <;> ring
  intro s t ht
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N :=
    ⟨s.sup id + 1, fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  let t' : ℕ → Set Bool := fun i => if i ∈ s then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := fun i => by
    simp only [t']; split_ifs; exacts [ht i, MeasurableSet.univ]
  have hset : Set.pi (↑s) t = Set.pi (↑(Finset.range N)) t' := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, t']
    constructor
    · intro h i _; split_ifs with hi; exacts [h i hi, Set.mem_univ _]
    · intro h i hi; have := h i (hN hi); rwa [if_pos hi] at this
  have hprod : ∏ i ∈ s, fairBitLaw (t i) = ∏ i ∈ Finset.range N, fairBitLaw (t' i) := by
    rw [← Finset.prod_subset hN (fun i _ hi => by simp only [t', if_neg hi, measure_univ])]
    exact Finset.prod_congr rfl (fun i hi => by simp [t', hi])
  rw [hset, hprod]
  exact key N t' ht'

lemma ctx_lintegral_split {F : (ℕ → Bool) → ENNReal} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂fairMeasure = 2⁻¹ * ∫⁻ ω, F (ctx_cons true ω) ∂fairMeasure +
      2⁻¹ * ∫⁻ ω, F (ctx_cons false ω) ∂fairMeasure := by
  conv_lhs => rw [ctx_fair_split]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hF (ctx_measurable_cons true), lintegral_map hF (ctx_measurable_cons false)]
  rfl

namespace CT
variable {α β : Type}

lemma ctx_walk_node (t e : CT α) (ω : ℕ → Bool) :
    (node t e).walk ω =
      if ω 0 then ((t.walk (fun j => ω (j + 1))).1, (t.walk (fun j => ω (j + 1))).2 + 1)
      else ((e.walk (fun j => ω (j + 1))).1, (e.walk (fun j => ω (j + 1))).2 + 1) := by
  cases h : ω 0 <;> simp [walk, h]

theorem walk_bind (T : CT α) (f : α → CT β) (ω : ℕ → Bool) :
    (T.bind f).walk ω =
      (((f (T.walk ω).1).walk (fun j => ω ((T.walk ω).2 + j))).1,
        (T.walk ω).2 + ((f (T.walk ω).1).walk (fun j => ω ((T.walk ω).2 + j))).2) := by
  induction T generalizing ω with
  | leaf a => simp [bind, walk]
  | node t e iht ihe =>
    have hf : ∀ r : ℕ, (fun j => ω (r + j + 1)) = (fun j => ω (r + 1 + j)) :=
      fun r => funext fun j => by congr 1; omega
    simp only [bind]
    rw [ctx_walk_node, ctx_walk_node]
    cases h : ω 0
    · simp only [Bool.false_eq_true, if_false]
      rw [ihe]
      simp only [hf]
      ext <;> simp; omega
    · simp only [if_true]
      rw [iht]
      simp only [hf]
      ext <;> simp; omega

theorem expect_bind (T : CT α) (f : α → CT β) (h : β → ENNReal) :
    (T.bind f).expect h = T.expect (fun a => (f a).expect h) := by
  induction T with
  | leaf a => rfl
  | node t e iht ihe => simp only [bind, expect, iht, ihe]

theorem expect_mono (T : CT α) {h h' : α → ENNReal} (hh : ∀ a, h a ≤ h' a) :
    T.expect h ≤ T.expect h' := by
  induction T with
  | leaf a => exact hh a
  | node t e iht ihe =>
    simp only [expect]
    gcongr

theorem expect_add (T : CT α) (h h' : α → ENNReal) :
    T.expect (fun a => h a + h' a) = T.expect h + T.expect h' := by
  induction T with
  | leaf a => rfl
  | node t e iht ihe =>
    simp only [expect, iht, ihe]
    rw [add_add_add_comm, ENNReal.add_div]

theorem expect_const (T : CT α) (x : ENNReal) : T.expect (fun _ => x) = x := by
  induction T with
  | leaf a => rfl
  | node t e iht ihe =>
    simp only [expect, iht, ihe]
    rw [ENNReal.add_div, ENNReal.add_halves]

theorem expect_iSup (T : CT α) (h : ℕ → α → ENNReal) (hm : Monotone h) :
    T.expect (fun a => ⨆ n, h n a) = ⨆ n, T.expect (h n) := by
  induction T with
  | leaf a => rfl
  | node t e iht ihe =>
    simp only [expect, iht, ihe]
    rw [ENNReal.iSup_add_iSup_of_monotone (fun n m hnm => expect_mono t (fun a => hm hnm a))
      (fun n m hnm => expect_mono e (fun a => hm hnm a)), ENNReal.iSup_div]

theorem walk_congr (T : CT α) (ω ω' : ℕ → Bool) (h : ∀ j < (T.walk ω).2, ω j = ω' j) :
    T.walk ω' = T.walk ω := by
  induction T generalizing ω ω' with
  | leaf a => rfl
  | node t e iht ihe =>
    have h0 : ω 0 = ω' 0 := h 0 (by rw [ctx_walk_node]; split <;> omega)
    rw [ctx_walk_node, ctx_walk_node, ← h0]
    cases hb : ω 0
    · simp only [Bool.false_eq_true, if_false]
      rw [ihe (fun j => ω (j + 1)) (fun j => ω' (j + 1))]
      intro j hj
      exact h (j + 1) (by rw [ctx_walk_node, hb]; simp only [Bool.false_eq_true, if_false]; omega)
    · simp only [if_true]
      rw [iht (fun j => ω (j + 1)) (fun j => ω' (j + 1))]
      intro j hj
      exact h (j + 1) (by rw [ctx_walk_node, hb]; simp only [if_true]; omega)

lemma ctx_measurable_walk {γ : Type*} [MeasurableSpace γ] (T : CT α) (g : α × ℕ → γ) :
    Measurable (fun ω => g (T.walk ω)) := by
  induction T generalizing g with
  | leaf a => simp only [walk]; exact measurable_const
  | node t e iht ihe =>
    have hs : Measurable (fun ω : ℕ → Bool => fun j => ω (j + 1)) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply _)
    have h1 := (iht (fun r => g (r.1, r.2 + 1))).comp hs
    have h2 := (ihe (fun r => g (r.1, r.2 + 1))).comp hs
    have hset : MeasurableSet {ω : ℕ → Bool | ω 0 = true} :=
      (measurable_pi_apply 0 : Measurable fun ω : ℕ → Bool => ω 0) (measurableSet_singleton true)
    convert Measurable.ite (p := fun ω : ℕ → Bool => ω 0 = true) hset h1 h2 using 1
    · funext ω
      rw [ctx_walk_node]
      split_ifs <;> rfl
    · exact fun ω => inferInstance

theorem lintegral_walk (T : CT α) (f : α → ENNReal) :
    ∫⁻ ω, f (T.walk ω).1 ∂fairMeasure = T.expect f := by
  induction T with
  | leaf a =>
    have : IsProbabilityMeasure fairMeasure := by unfold fairMeasure; infer_instance
    simp [walk, expect]
  | node t e iht ihe =>
    rw [ctx_lintegral_split (ctx_measurable_walk _ (fun r => f r.1))]
    simp only [ctx_walk_node, ctx_cons_zero, ctx_cons_succ, if_true, Bool.false_eq_true, if_false]
    rw [iht, ihe, expect, ENNReal.add_div, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]

theorem measurable_walk_fst (T : CT α) (p : α → Prop) :
    MeasurableSet {ω : ℕ → Bool | p (T.walk ω).1} :=
  measurableSet_setOfPred.2 (ctx_measurable_walk T (fun r => p r.1))

end CT

@[simp] lemma ctx_charge_flips (c : Config) (w b : ℕ) : (c.charge w b).flips = c.flips := rfl
@[simp] lemma ctx_charge_word (c : Config) (w b : ℕ) : (c.charge w b).word = c.word + w := rfl
@[simp] lemma ctx_charge_result (c : Config) (w b : ℕ) : (c.charge w b).result = c.result := rfl
@[simp] lemma ctx_next_flips (c : Config) : c.next.flips = c.flips := rfl
@[simp] lemma ctx_next_word (c : Config) : c.next.word = c.word := rfl
@[simp] lemma ctx_branch_flips (c : Config) (p : Prop) [Decidable p] (tgt : ℕ) :
    (c.branch p tgt).flips = c.flips := by
  unfold Config.branch; split_ifs <;> rfl
@[simp] lemma ctx_branch_word (c : Config) (p : Prop) [Decidable p] (tgt : ℕ) :
    (c.branch p tgt).word = c.word := by
  unfold Config.branch; split_ifs <;> rfl

lemma ctx_step_halted (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config)
    (h : c.result.isSome) : step P O ω ξ c = c := by
  simp [step, h]

lemma ctx_step_congr (P : Program) (O : Oracle) (ω ω' : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config)
    (h : ω c.flips = ω' c.flips) : step P O ω ξ c = step P O ω' ξ c := by
  unfold step
  split_ifs
  · rfl
  · cases P[c.pc]? with
    | none => rfl
    | some ins => cases ins <;> first | rfl | simp only [exec, h]

lemma ctx_step_flips (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) :
    (step P O ω ξ c).flips ≤ c.flips + 1 := by
  unfold step
  split_ifs
  · omega
  · cases P[c.pc]? with
    | none => simp
    | some ins =>
      cases ins <;> simp only [exec] <;> (try split) <;> simp

lemma ctx_step_word (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config)
    (h : c.result = none) : c.word + 1 ≤ (step P O ω ξ c).word := by
  unfold step
  simp only [h, Option.isSome_none, Bool.false_eq_true, if_false]
  cases P[c.pc]? with
  | none => simp
  | some ins =>
    cases ins <;> simp only [exec] <;> (try split) <;> simp <;> omega

lemma ctx_run_succ (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (init : Config)
    (t : ℕ) : run P O ω ξ init (t + 1) = step P O ω ξ (run P O ω ξ init t) := rfl

theorem run_halted (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (init : Config)
    (t s : ℕ) (h : (run P O ω ξ init t).result.isSome) :
    run P O ω ξ init (t + s) = run P O ω ξ init t := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc, ctx_run_succ, ih, ctx_step_halted _ _ _ _ _ h]

lemma ctx_run_flips (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (init : Config)
    (t : ℕ) : (run P O ω ξ init t).flips ≤ init.flips + t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [ctx_run_succ]
    have := ctx_step_flips P O ω ξ (run P O ω ξ init t)
    omega

theorem run_congr (P : Program) (O : Oracle) (ω ω' : ℕ → Bool) (ξ : ℕ → ℕ → Bool)
    (init : Config) (t : ℕ) (h : ∀ j < init.flips + t, ω j = ω' j) :
    run P O ω ξ init t = run P O ω' ξ init t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ctx_run_succ, ctx_run_succ, ih (fun j hj => h j (by omega))]
    apply ctx_step_congr
    have := ctx_run_flips P O ω' ξ init t
    exact h _ (by omega)

theorem run_word_ge (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (init : Config)
    (t : ℕ) (h : (run P O ω ξ init t).result = none) :
    init.word + t ≤ (run P O ω ξ init t).word := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have hprev : (run P O ω ξ init t).result = none := by
      cases hr : (run P O ω ξ init t).result with
      | none => rfl
      | some b =>
        have := ctx_step_halted P O ω ξ (run P O ω ξ init t) (by simp [hr])
        rw [ctx_run_succ, this, hr] at h
        exact absurd h (by simp)
    have h1 := ih hprev
    have h2 := ctx_step_word P O ω ξ (run P O ω ξ init t) hprev
    rw [ctx_run_succ]
    omega

lemma ctx_measurable_run {γ : Type*} [MeasurableSpace γ] (P : Program) (O : Oracle)
    (ξ : ℕ → ℕ → Bool) (init : Config) (t : ℕ) (g : Config → γ) :
    Measurable (fun ω => g (run P O ω ξ init t)) :=
  ctx_measurable_of_dep _ (init.flips + t) (fun ω ω' h => by rw [run_congr P O ω ω' ξ init t h])

lemma ctx_outcome_some_iff (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool)
    (init : Config) (b : Bool) :
    outcome P O ω ξ init = some b ↔ ∃ t, (run P O ω ξ init t).result = some b := by
  unfold outcome finalConfig
  constructor
  · intro ho
    split_ifs at ho with h
    · exact ⟨_, by simpa using ho⟩
    · simp at ho
  · rintro ⟨t, ht⟩
    have h : ∃ t, (run P O ω ξ init t).result.isSome := ⟨t, by simp [ht]⟩
    rw [dif_pos h]
    simp only [Option.bind_some]
    classical
    have hle : Nat.find h ≤ t := Nat.find_min' h (by simp [ht])
    have := run_halted P O ω ξ init (Nat.find h) (t - Nat.find h) (Nat.find_spec h)
    rw [Nat.add_sub_cancel' hle] at this
    convert ht using 2
    convert this.symm

lemma ctx_outcome_none_iff (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool)
    (init : Config) :
    outcome P O ω ξ init = none ↔ ∀ t, (run P O ω ξ init t).result = none := by
  unfold outcome finalConfig
  split_ifs with h
  · simp only [Option.bind_some]
    constructor
    · intro h'
      have := Nat.find_spec h
      rw [h'] at this
      simp at this
    · intro h'; exact h' _
  · simp only [Option.bind_none, true_iff]
    intro t
    push Not at h
    simpa using h t

theorem measurableSet_outcome (P : Program) (O : Oracle) (ξ : ℕ → ℕ → Bool) (init : Config)
    (o : Option Bool) :
    MeasurableSet {ω : ℕ → Bool | outcome P O ω ξ init = o} := by
  cases o with
  | none =>
    have : {ω : ℕ → Bool | outcome P O ω ξ init = none} =
        ⋂ t, {ω | (run P O ω ξ init t).result = none} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, ctx_outcome_none_iff]
    rw [this]
    exact MeasurableSet.iInter fun t =>
      measurableSet_setOfPred.2 (ctx_measurable_run P O ξ init t (fun c => c.result = none))
  | some b =>
    have : {ω : ℕ → Bool | outcome P O ω ξ init = some b} =
        ⋃ t, {ω | (run P O ω ξ init t).result = some b} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ctx_outcome_some_iff]
    rw [this]
    exact MeasurableSet.iUnion fun t =>
      measurableSet_setOfPred.2 (ctx_measurable_run P O ξ init t (fun c => c.result = some b))

theorem measurable_wordWork (P : Program) (O : Oracle) (ξ : ℕ → ℕ → Bool) (init : Config) :
    Measurable (fun ω => wordWork P O ω ξ init) := by
  unfold wordWork
  exact Measurable.iSup fun t => ctx_measurable_run P O ξ init t (fun c => (c.word : ENNReal))

theorem measurable_bitWork (P : Program) (O : Oracle) (ξ : ℕ → ℕ → Bool) (init : Config) :
    Measurable (fun ω => bitWork P O ω ξ init) := by
  unfold bitWork
  exact Measurable.iSup fun t => ctx_measurable_run P O ξ init t (fun c => (c.bit : ENNReal))

theorem ae_halts_of_lintegral_lt_top (P : Program) (O : Oracle) (ξ : ℕ → ℕ → Bool)
    (init : Config) (h : ∫⁻ ω, wordWork P O ω ξ init ∂fairMeasure < ⊤) :
    ∀ᵐ ω ∂fairMeasure, outcome P O ω ξ init ≠ none := by
  filter_upwards [ae_lt_top (measurable_wordWork P O ξ init) h.ne] with ω hω
  intro ho
  rw [ctx_outcome_none_iff] at ho
  have hle : ∀ t : ℕ, (t : ENNReal) ≤ wordWork P O ω ξ init := fun t =>
    le_trans (by exact_mod_cast (le_trans (Nat.le_add_left t init.word)
      (run_word_ge P O ω ξ init t (ho t))))
      (le_iSup (fun t => ((run P O ω ξ init t).word : ENNReal)) t)
  have htop : wordWork P O ω ξ init = ⊤ := by
    rw [← top_le_iff, ← ENNReal.iSup_natCast]
    exact iSup_le hle
  exact absurd htop hω.ne

end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local

variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

noncomputable def rulesF (f g : Config → ENNReal) : Res → ENNReal
  | .done c' => f c'
  | .part c' => g c'

theorem rules_E_def (S : Stmt) (n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ S n f g c = (sem O ξ S n c).expect (rulesF f g) := by
  unfold E; congr 1

theorem rules_exec_costs (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (i : Instr) :
    c.word ≤ (exec O ω ξ c i).word ∧ c.bit ≤ (exec O ω ξ c i).bit := by
  cases i <;> simp [exec, Config.charge, Config.next, Config.branch] <;> (try split) <;> simp

theorem rules_after_costs (C : Cond) (c : Config) :
    c.word ≤ (C.after c).word ∧ c.bit ≤ (C.after c).bit := by
  simp [Cond.after, Config.charge]

theorem rules_jmpC_costs (c : Config) : c.word ≤ (jmpC c).word ∧ c.bit ≤ (jmpC c).bit := by
  simp [jmpC, Config.charge]

theorem rules_nbrSome_costs (d x i u : ℕ) (c : Config) :
    c.word ≤ (nbrSome d x i u c).word ∧ c.bit ≤ (nbrSome d x i u c).bit := by
  simp [nbrSome, Config.charge]

theorem rules_nbrNone_costs (x i : ℕ) (c : Config) :
    c.word ≤ (nbrNone x i c).word ∧ c.bit ≤ (nbrNone x i c).bit := by
  simp [nbrNone, Config.charge]

theorem rules_All_imp {α : Type} {p q : α → Prop} (T : CT α) (hT : T.All p)
    (h : ∀ a, p a → q a) : T.All q := by
  induction T with
  | leaf a => exact h a hT
  | node t e iht ihe => exact ⟨iht hT.1, ihe hT.2⟩

theorem rules_All_bind {α β : Type} {p : α → Prop} {q : β → Prop} (T : CT α) (f : α → CT β)
    (hT : T.All p) (hf : ∀ a, p a → (f a).All q) : (T.bind f).All q := by
  induction T with
  | leaf a => exact hf a hT
  | node t e iht ihe => exact ⟨iht hT.1, ihe hT.2⟩

theorem rules_expect_mono_all {α : Type} {p : α → Prop} (T : CT α) (hT : T.All p)
    {h h' : α → ENNReal} (hh : ∀ a, p a → h a ≤ h' a) : T.expect h ≤ T.expect h' := by
  induction T with
  | leaf a => exact hh a hT
  | node t e iht ihe =>
    simp only [CT.expect]
    gcongr
    exacts [iht hT.1, ihe hT.2]

theorem rules_expect_mul_left {α : Type} (T : CT α) (h : α → ENNReal) (x : ENNReal) :
    T.expect (fun a => x * h a) = x * T.expect h := by
  induction T with
  | leaf a => rfl
  | node t e iht ihe =>
    simp only [CT.expect, iht, ihe]
    rw [← mul_add, mul_div_assoc]

def rulesW (w n : ℕ) : Res → Prop
  | .done c' => w ≤ c'.word
  | .part c' => w + n ≤ c'.word

theorem rulesW_mono {w w' n : ℕ} (h : w' ≤ w) (r : Res) (hr : rulesW w n r) : rulesW w' n r := by
  cases r <;> simp only [rulesW] at hr ⊢ <;> omega

theorem rules_sem_word_aux (n : ℕ)
    (hprev : ∀ m, n = m + 1 → ∀ S c, (sem O ξ S m c).All (rulesW c.word m)) :
    ∀ S c, (sem O ξ S n c).All (rulesW c.word n) := by
  intro S
  induction S with
  | skip => intro c; rw [sem.eq_1]; exact le_rfl
  | ins i =>
    intro c
    by_cases hi : ∃ d, i = .flip d
    · obtain ⟨d, rfl⟩ := hi
      rw [sem.eq_2]
      exact ⟨(rules_exec_costs _ _ _ _ _).1, (rules_exec_costs _ _ _ _ _).1⟩
    · push Not at hi
      rw [sem.eq_3 _ _ _ _ _ (fun d hd => hi d hd)]
      exact (rules_exec_costs _ _ _ _ _).1
  | seq s t ihs iht =>
    intro c
    rw [sem.eq_4]
    refine rules_All_bind _ _ (ihs c) ?_
    intro r hr
    cases r with
    | done c' =>
      exact rules_All_imp _ (iht c') (fun r' h' => rulesW_mono hr r' h')
    | part c' => exact hr
  | ite C s t ihs iht =>
    intro c
    rw [sem.eq_5]
    split_ifs
    · exact rules_All_imp _ (ihs _) (fun r' h' => rulesW_mono (rules_after_costs C c).1 r' h')
    · refine rules_All_bind _ _ (iht (C.after c)) ?_
      intro r hr
      cases r with
      | done c' =>
        show c.word ≤ (jmpC c').word
        have := (rules_after_costs C c).1
        have := (rules_jmpC_costs c').1
        simp only [rulesW] at hr
        omega
      | part c' =>
        show c.word + n ≤ c'.word
        have := (rules_after_costs C c).1
        simp only [rulesW] at hr
        omega
  | loop C s ihs =>
    intro c
    cases n with
    | zero => rw [sem.eq_6]; show c.word + 0 ≤ c.word; omega
    | succ m =>
      rw [sem.eq_7]
      split_ifs
      · refine rules_All_bind _ _ (ihs (C.after c)) ?_
        intro r hr
        cases r with
        | done c' =>
          refine rules_All_imp _ (hprev m rfl _ (jmpC c')) ?_
          intro r' h'
          have := (rules_after_costs C c).1
          have := (rules_jmpC_costs c').1
          simp only [rulesW] at hr
          cases r' <;> simp only [rulesW] at h' ⊢ <;> simp [jmpC, Config.charge] at h' <;> omega
        | part c' =>
          show c.word + (m + 1) ≤ c'.word
          have := (rules_after_costs C c).1
          simp only [rulesW] at hr
          omega
      · show c.word ≤ (jmpC (C.after c)).word
        have := (rules_after_costs C c).1
        have := (rules_jmpC_costs (C.after c)).1
        omega
  | nbr d x i s t ihs iht =>
    intro c
    rw [sem.eq_8]
    split
    · rename_i u _
      refine rules_All_bind _ _ (ihs _) ?_
      intro r hr
      have := (rules_nbrSome_costs d x i u c).1
      cases r with
      | done c' =>
        show c.word ≤ (jmpC c').word
        have := (rules_jmpC_costs c').1
        simp only [rulesW] at hr
        omega
      | part c' =>
        show c.word + n ≤ c'.word
        simp only [rulesW] at hr
        omega
    · exact rules_All_imp _ (iht _) (fun r' h' => rulesW_mono (rules_nbrNone_costs x i c).1 r' h')

theorem rules_sem_word (n : ℕ) : ∀ S c, (sem O ξ S n c).All (rulesW c.word n) := by
  induction n with
  | zero => exact rules_sem_word_aux 0 (fun m h => absurd h (by omega))
  | succ m ih =>
    refine rules_sem_word_aux (m + 1) (fun k hk => ?_)
    obtain rfl : k = m := by omega
    exact ih

theorem rules_iSup_succ {a : ℕ → ENNReal} (ha : Monotone a) : ⨆ n, a n = ⨆ n, a (n + 1) :=
  le_antisymm (iSup_le fun n => le_iSup_of_le n (ha (Nat.le_succ n)))
    (iSup_le fun n => le_iSup a (n + 1))

theorem E_skip (n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ .skip n f g c = f c := by
  rw [rules_E_def, sem.eq_1]; rfl

theorem E_ins (i : Instr) (hi : ∀ d, i ≠ .flip d) (n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ (.ins i) n f g c = f (exec O (fun _ => false) ξ c i) := by
  rw [rules_E_def, sem.eq_3 _ _ _ _ _ (fun d hd => hi d hd)]; rfl

theorem E_flip (d n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ (.ins (.flip d)) n f g c =
      (f (exec O (fun _ => true) ξ c (.flip d)) + f (exec O (fun _ => false) ξ c (.flip d))) / 2 := by
  rw [rules_E_def, sem.eq_2]; rfl

theorem E_seq (s t : Stmt) (n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ (.seq s t) n f g c = E O ξ s n (fun c' => E O ξ t n f g c') g c := by
  rw [rules_E_def, sem.eq_4, CT.expect_bind, rules_E_def]
  congr 1; funext r; cases r with
  | done c' => simp only [onDone, rulesF, rules_E_def]
  | part c' => rfl

theorem E_ite (C : Cond) (s t : Stmt) (n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ (.ite C s t) n f g c =
      if C.holds c then E O ξ s n f g (C.after c)
      else E O ξ t n (fun c' => f (jmpC c')) g (C.after c) := by
  rw [rules_E_def, sem.eq_5]
  split_ifs
  · rw [rules_E_def]
  · rw [CT.expect_bind, rules_E_def]
    congr 1; funext r; cases r <;> rfl

theorem E_loop_zero (C : Cond) (s : Stmt) (f g : Config → ENNReal) (c : Config) :
    E O ξ (.loop C s) 0 f g c = g c := by
  rw [rules_E_def, sem.eq_6]; rfl

theorem E_loop_succ (C : Cond) (s : Stmt) (n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ (.loop C s) (n + 1) f g c =
      if C.holds c then
        E O ξ s (n + 1) (fun c' => E O ξ (.loop C s) n f g (jmpC c')) g (C.after c)
      else f (jmpC (C.after c)) := by
  rw [rules_E_def, sem.eq_7]
  split_ifs
  · rw [CT.expect_bind, rules_E_def]
    congr 1; funext r; cases r with
    | done c' => simp only [onDone, rulesF, rules_E_def]
    | part c' => rfl
  · rfl

theorem E_nbr (d x i : ℕ) (s t : Stmt) (n : ℕ) (f g : Config → ENNReal) (c : Config) :
    E O ξ (.nbr d x i s t) n f g c =
      match O.neighbor (c.L x) (c.A i) with
      | some u => E O ξ s n (fun c' => f (jmpC c')) g (nbrSome d x i u c)
      | none => E O ξ t n f g (nbrNone x i c) := by
  rw [rules_E_def, sem.eq_8]
  rcases O.neighbor (c.L x) (c.A i) with _ | u
  · dsimp only; rw [rules_E_def]
  · dsimp only
    rw [CT.expect_bind, rules_E_def]
    congr 1; funext r; cases r <;> rfl

theorem E_mono (S : Stmt) (n : ℕ) {f f' g g' : Config → ENNReal} (hf : ∀ c, f c ≤ f' c)
    (hg : ∀ c, g c ≤ g' c) (c : Config) : E O ξ S n f g c ≤ E O ξ S n f' g' c := by
  rw [rules_E_def, rules_E_def]
  exact CT.expect_mono _ (fun r => by cases r <;> simp only [rulesF] <;> simp [hf, hg])

theorem E_add (S : Stmt) (n : ℕ) (f f' g g' : Config → ENNReal) (c : Config) :
    E O ξ S n (fun x => f x + f' x) (fun x => g x + g' x) c =
      E O ξ S n f g c + E O ξ S n f' g' c := by
  simp only [rules_E_def]
  rw [← CT.expect_add]
  congr 1; funext r; cases r <;> rfl

theorem E_const (S : Stmt) (n : ℕ) (x : ENNReal) (c : Config) :
    E O ξ S n (fun _ => x) (fun _ => x) c = x := by
  rw [rules_E_def]
  have : rulesF (fun _ => x) (fun _ => x) = fun _ => x := by funext r; cases r <;> rfl
  rw [this, CT.expect_const]

theorem rules_fuel_step (n : ℕ)
    (hprev : ∀ m, n = m + 1 → ∀ S f c, E O ξ S m f 0 c ≤ E O ξ S (m + 1) f 0 c) :
    ∀ S f c, E O ξ S n f 0 c ≤ E O ξ S (n + 1) f 0 c := by
  intro S
  induction S with
  | skip => intro f c; rw [E_skip, E_skip]
  | ins i =>
    intro f c
    by_cases hi : ∃ d, i = .flip d
    · obtain ⟨d, rfl⟩ := hi
      rw [E_flip, E_flip]
    · push Not at hi
      rw [E_ins _ hi, E_ins _ hi]
  | seq s t ihs iht =>
    intro f c
    rw [E_seq, E_seq]
    exact (ihs _ c).trans (E_mono _ _ (fun c' => iht f c') (fun _ => le_rfl) c)
  | ite C s t ihs iht =>
    intro f c
    rw [E_ite, E_ite]
    split_ifs
    exacts [ihs f _, iht _ _]
  | loop C s ihs =>
    intro f c
    cases n with
    | zero => rw [E_loop_zero]; exact zero_le
    | succ m =>
      rw [E_loop_succ, E_loop_succ]
      split_ifs
      · exact (ihs _ _).trans
          (E_mono _ _ (fun c' => hprev m rfl _ _ _) (fun _ => le_rfl) _)
      · exact le_rfl
  | nbr d x i s t ihs iht =>
    intro f c
    rw [E_nbr, E_nbr]
    split
    exacts [ihs _ _, iht _ _]

theorem E_fuel_mono (S : Stmt) (n : ℕ) (f : Config → ENNReal) (c : Config) :
    E O ξ S n f 0 c ≤ E O ξ S (n + 1) f 0 c := by
  induction n generalizing S f c with
  | zero => exact rules_fuel_step 0 (fun m h => absurd h (by omega)) S f c
  | succ m ih =>
    refine rules_fuel_step (m + 1) (fun k hk => ?_) S f c
    obtain rfl : k = m := by omega
    exact ih

theorem E_fuel_mono' (S : Stmt) {n m : ℕ} (h : n ≤ m) (f : Config → ENNReal) (c : Config) :
    E O ξ S n f 0 c ≤ E O ξ S m f 0 c := by
  have hm : Monotone (fun k => E O ξ S k f 0 c) :=
    monotone_nat_of_le_succ (fun k => E_fuel_mono S k f c)
  exact hm h

theorem E_loop_park (C : Cond) (s : Stmt) (f g X : Config → ENNReal) (hg : ∀ c, g c ≤ X c)
    (hbody : ∀ c, C.holds c = true → ∀ m,
      E O ξ s m (fun c' => X (jmpC c')) g (C.after c) ≤ X c)
    (hexit : ∀ c, C.holds c = false → f (jmpC (C.after c)) ≤ X c) :
    ∀ n c, E O ξ (.loop C s) n f g c ≤ X c := by
  intro n
  induction n with
  | zero => intro c; rw [E_loop_zero]; exact hg c
  | succ n ih =>
    intro c
    rw [E_loop_succ]
    split_ifs with h
    · exact (E_mono _ _ (fun c' => ih (jmpC c')) (fun _ => le_rfl) _).trans (hbody c h _)
    · exact hexit c (by simpa using h)

theorem rules_E_iSup (S : Stmt) (n : ℕ) (h : ℕ → Config → ENNReal) (hm : Monotone h)
    (g : Config → ENNReal) (c : Config) :
    E O ξ S n (fun c' => ⨆ m, h m c') g c = ⨆ m, E O ξ S n (h m) g c := by
  simp only [rules_E_def]
  rw [← CT.expect_iSup _ (fun m => rulesF (h m) g)
    (fun a b hab r => by cases r <;> simp only [rulesF]; exacts [hm hab _, le_rfl])]
  congr 1; funext r; cases r <;> simp [rulesF]

theorem Ep_mono (S : Stmt) {f f' : Config → ENNReal} (hf : ∀ c, f c ≤ f' c) (c : Config) :
    Ep O ξ S f c ≤ Ep O ξ S f' c := by
  unfold Ep; exact iSup_mono fun n => E_mono _ _ hf (fun _ => le_rfl) c

theorem Ep_add (S : Stmt) (f f' : Config → ENNReal) (c : Config) :
    Ep O ξ S (fun x => f x + f' x) c = Ep O ξ S f c + Ep O ξ S f' c := by
  unfold Ep
  rw [ENNReal.iSup_add_iSup_of_monotone (fun a b h => E_fuel_mono' S h f c)
    (fun a b h => E_fuel_mono' S h f' c)]
  congr 1; funext n
  have := E_add (O := O) (ξ := ξ) S n f f' 0 0 c
  simp only [Pi.zero_apply, add_zero] at this
  exact this

theorem Ep_seq (s t : Stmt) (f : Config → ENNReal) (c : Config) :
    Ep O ξ (.seq s t) f c = Ep O ξ s (fun c' => Ep O ξ t f c') c := by
  unfold Ep
  simp only [E_seq]
  apply le_antisymm
  · exact iSup_mono fun n => E_mono _ _ (fun c' => le_iSup (fun m => E O ξ t m f 0 c') n)
      (fun _ => le_rfl) c
  · refine iSup_le fun n => ?_
    refine (rules_E_iSup s n (fun m c' => E O ξ t m f 0 c')
      (fun a b h c' => E_fuel_mono' t h f c') 0 c).le.trans ?_
    refine iSup_le fun m => le_iSup_of_le (max n m) ?_
    exact (E_fuel_mono' s (le_max_left n m) _ c).trans
      (E_mono _ _ (fun c' => E_fuel_mono' t (le_max_right n m) f c') (fun _ => le_rfl) c)

theorem Ep_ite (C : Cond) (s t : Stmt) (f : Config → ENNReal) (c : Config) :
    Ep O ξ (.ite C s t) f c =
      if C.holds c then Ep O ξ s f (C.after c)
      else Ep O ξ t (fun c' => f (jmpC c')) (C.after c) := by
  unfold Ep
  simp only [E_ite]
  split_ifs <;> rfl

theorem Ep_ins (i : Instr) (hi : ∀ d, i ≠ .flip d) (f : Config → ENNReal) (c : Config) :
    Ep O ξ (.ins i) f c = f (exec O (fun _ => false) ξ c i) := by
  unfold Ep; simp only [E_ins _ hi, iSup_const]

theorem Ep_flip (d : ℕ) (f : Config → ENNReal) (c : Config) :
    Ep O ξ (.ins (.flip d)) f c =
      (f (exec O (fun _ => true) ξ c (.flip d)) + f (exec O (fun _ => false) ξ c (.flip d))) / 2 := by
  unfold Ep; simp only [E_flip, iSup_const]

theorem Ep_nbr (d x i : ℕ) (s t : Stmt) (f : Config → ENNReal) (c : Config) :
    Ep O ξ (.nbr d x i s t) f c =
      match O.neighbor (c.L x) (c.A i) with
      | some u => Ep O ξ s (fun c' => f (jmpC c')) (nbrSome d x i u c)
      | none => Ep O ξ t f (nbrNone x i c) := by
  unfold Ep
  simp only [E_nbr]
  split <;> rfl

theorem Ep_loop (C : Cond) (s : Stmt) (f : Config → ENNReal) (c : Config) :
    Ep O ξ (.loop C s) f c =
      if C.holds c then Ep O ξ s (fun c' => Ep O ξ (.loop C s) f (jmpC c')) (C.after c)
      else f (jmpC (C.after c)) := by
  unfold Ep
  refine (rules_iSup_succ (a := fun n => E O ξ (.loop C s) n f 0 c)
    (fun a b h => E_fuel_mono' _ h f c)).trans ?_
  simp only [E_loop_succ]
  split_ifs with hc
  · apply le_antisymm
    · exact iSup_le fun n => le_iSup_of_le (n + 1)
        (E_mono _ _ (fun c' => le_iSup (fun m => E O ξ (.loop C s) m f 0 (jmpC c')) n)
          (fun _ => le_rfl) _)
    · refine iSup_le fun k => ?_
      refine (rules_E_iSup s k (fun m c' => E O ξ (.loop C s) m f 0 (jmpC c'))
        (fun a b h c' => E_fuel_mono' _ h f _) 0 _).le.trans ?_
      refine iSup_le fun m => le_iSup_of_le (max k m) ?_
      exact (E_fuel_mono' s ((le_max_left k m).trans (Nat.le_succ _)) _ _).trans
        (E_mono _ _ (fun c' => E_fuel_mono' _ (le_max_right k m) f _) (fun _ => le_rfl) _)
  · simp

theorem Ep_loop_park (C : Cond) (s : Stmt) (f X : Config → ENNReal)
    (hbody : ∀ c, C.holds c = true → Ep O ξ s (fun c' => X (jmpC c')) (C.after c) ≤ X c)
    (hexit : ∀ c, C.holds c = false → f (jmpC (C.after c)) ≤ X c) :
    ∀ c, Ep O ξ (.loop C s) f c ≤ X c := by
  intro c
  unfold Ep
  exact iSup_le fun n => E_loop_park C s f 0 X (fun _ => zero_le)
    (fun c' hc m => (le_iSup (fun m => E O ξ s m (fun c'' => X (jmpC c'')) 0 (C.after c')) m).trans
      (hbody c' hc)) hexit n c

theorem Ep_le_one (S : Stmt) (f : Config → ENNReal) (hf : ∀ c, f c ≤ 1) (c : Config) :
    Ep O ξ S f c ≤ 1 := by
  unfold Ep; refine iSup_le fun n => ?_
  calc E O ξ S n f 0 c ≤ E O ξ S n (fun _ => 1) (fun _ => 1) c :=
        E_mono _ _ hf (fun _ => zero_le) c
    _ = 1 := E_const _ _ _ _

theorem Ep_one_of_cost (S : Stmt) (c : Config) (B : ENNReal) (hB : B ≠ ⊤)
    (h : ∀ n, E O ξ S n (fun _ => 0) (fun c' => (c'.word : ENNReal)) c ≤ B) :
    Ep O ξ S (fun _ => 1) c = 1 := by
  have hsum : ∀ n, E O ξ S n (fun _ => 1) 0 c + E O ξ S n 0 (fun _ => 1) c = 1 := by
    intro n
    have := E_add (O := O) (ξ := ξ) S n (fun _ => 1) 0 0 (fun _ => 1) c
    simp only [Pi.zero_apply, add_zero, zero_add, E_const] at this
    exact this.symm
  have hpart : ∀ n : ℕ, (n : ENNReal) * E O ξ S n 0 (fun _ => 1) c ≤ B := by
    intro n
    refine le_trans ?_ (h n)
    rw [rules_E_def, rules_E_def, ← rules_expect_mul_left]
    refine rules_expect_mono_all _ (rules_sem_word n S c) ?_
    intro r hr
    cases r with
    | done c' => simp [rulesF]
    | part c' =>
      simp only [rulesW] at hr
      simp only [rulesF, mul_one]
      exact_mod_cast (by omega : n ≤ c'.word)
  unfold Ep
  apply le_antisymm
  · exact iSup_le fun n => (E_mono S n (fun _ => le_rfl) (fun _ => zero_le) c).trans
      (E_const S n 1 c).le
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε0 : (ε : ENNReal) ≠ 0 := by simpa using hε.ne'
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hB hε0)
    have hBn : B < n * ε := (ENNReal.div_lt_iff (Or.inl hε0) (Or.inl ENNReal.coe_ne_top)).1 hn
    have hp : E O ξ S n 0 (fun _ => 1) c ≤ ε := by
      by_contra hc
      push Not at hc
      have : (n : ENNReal) * ε ≤ n * E O ξ S n 0 (fun _ => 1) c := by gcongr
      exact absurd (this.trans (hpart n)) (not_le.2 hBn)
    calc (1 : ENNReal) = E O ξ S n (fun _ => 1) 0 c + E O ξ S n 0 (fun _ => 1) c := (hsum n).symm
      _ ≤ (⨆ n, E O ξ S n (fun _ => 1) 0 c) + ε :=
        add_le_add (le_iSup (fun n => E O ξ S n (fun _ => 1) 0 c) n) hp

theorem Ep_exact (S : Stmt) (c : Config) (f₁ f₂ : Config → ENNReal) (p : ENNReal)
    (hsum : ∀ x, f₁ x + f₂ x = 1) (hterm : Ep O ξ S (fun _ => 1) c = 1) (hp : p ≤ 1)
    (h1 : Ep O ξ S f₁ c ≤ p) (h2 : Ep O ξ S f₂ c ≤ 1 - p) : Ep O ξ S f₁ c = p := by
  have hadd := Ep_add (O := O) (ξ := ξ) S f₁ f₂ c
  have hfun : (fun x => f₁ x + f₂ x) = fun _ => 1 := funext hsum
  rw [hfun, hterm] at hadd
  have h2ne : Ep O ξ S f₂ c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h2.trans tsub_le_self)
  have heq : Ep O ξ S f₁ c = 1 - Ep O ξ S f₂ c := ENNReal.eq_sub_of_add_eq h2ne hadd.symm
  apply le_antisymm h1
  rw [heq]
  calc p = 1 - (1 - p) := (ENNReal.sub_sub_cancel ENNReal.one_ne_top hp).symm
    _ ≤ 1 - Ep O ξ S f₂ c := tsub_le_tsub_left h2 1

theorem DExec.sem_eventually {S : Stmt} {c c' : Config} (h : DExec O ξ S c c') :
    ∃ N, ∀ n ≥ N, sem O ξ S n c = .leaf (.done c') := by
  induction h with
  | skip c => exact ⟨0, fun n _ => sem.eq_1 ..⟩
  | ins i c hi => exact ⟨0, fun n _ => sem.eq_3 _ _ _ _ _ (fun d hd => hi d hd)⟩
  | seq s t c c₁ c₂ _ _ ih1 ih2 =>
    obtain ⟨N1, h1⟩ := ih1
    obtain ⟨N2, h2⟩ := ih2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [sem.eq_4, h1 n (le_of_max_le_left hn)]
    simp only [CT.bind, onDone]
    exact h2 n (le_of_max_le_right hn)
  | iteT C s t c c' hc _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, fun n hn => by rw [sem.eq_5, if_pos hc]; exact hN n hn⟩
  | iteF C s t c c' hc _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, fun n hn => by rw [sem.eq_5, if_neg (by simp [hc]), hN n hn]; rfl⟩
  | loopT C s c c₁ c₂ hc _ _ ih1 ih2 =>
    obtain ⟨N1, h1⟩ := ih1
    obtain ⟨N2, h2⟩ := ih2
    refine ⟨N1 + N2 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sem.eq_7, if_pos hc, h1 (m + 1) (by omega)]
    simp only [CT.bind, onDone]
    exact h2 m (by omega)
  | loopF C s c hc =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sem.eq_7, if_neg (by simp [hc])]
  | nbrS d x i s t c c' u hu _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N, fun n hn => ?_⟩
    rw [sem.eq_8]
    simp only [hu]
    rw [hN n hn]
    rfl
  | nbrN d x i s t c c' hu _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N, fun n hn => ?_⟩
    rw [sem.eq_8]
    simp only [hu]
    exact hN n hn

theorem DExec.Ep_eq {S : Stmt} {c c' : Config} (h : DExec O ξ S c c') (f : Config → ENNReal) :
    Ep O ξ S f c = f c' := by
  obtain ⟨N, hN⟩ := h.sem_eventually
  have hE : ∀ n ≥ N, E O ξ S n f 0 c = f c' := fun n hn => by rw [rules_E_def, hN n hn]; rfl
  unfold Ep
  apply le_antisymm
  · exact iSup_le fun n => (E_fuel_mono' S (le_max_left n N) f c).trans
      (hE _ (le_max_right n N)).le
  · exact le_iSup_of_le N (hE N le_rfl).ge

theorem DExec.costs {S : Stmt} {c c' : Config} (h : DExec O ξ S c c') :
    c.word ≤ c'.word ∧ c.bit ≤ c'.bit := by
  induction h with
  | skip c => exact ⟨le_rfl, le_rfl⟩
  | ins i c hi => exact rules_exec_costs _ _ _ _ _
  | seq s t c c₁ c₂ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  | iteT C s t c c' hc _ ih =>
    have := rules_after_costs C c
    exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  | iteF C s t c c' hc _ ih =>
    have := rules_after_costs C c
    have := rules_jmpC_costs c'
    omega
  | loopT C s c c₁ c₂ hc _ _ ih1 ih2 =>
    have := rules_after_costs C c
    have := rules_jmpC_costs c₁
    omega
  | loopF C s c hc =>
    have := rules_after_costs C c
    have := rules_jmpC_costs (C.after c)
    omega
  | nbrS d x i s t c c' u hu _ ih =>
    have := rules_nbrSome_costs d x i u c
    have := rules_jmpC_costs c'
    omega
  | nbrN d x i s t c c' hu _ ih =>
    have := rules_nbrNone_costs x i c
    omega

theorem rules_dexec_shape {S : Stmt} {c c' : Config} (h : DExec O ξ S c c') :
    ∀ n, sem O ξ S n c = .leaf (.done c') ∨
      ∃ x, sem O ξ S n c = .leaf (.part x) ∧ x.word ≤ c'.word ∧ x.bit ≤ c'.bit := by
  induction h with
  | skip c => exact fun n => Or.inl (sem.eq_1 ..)
  | ins i c hi => exact fun n => Or.inl (sem.eq_3 _ _ _ _ _ (fun d hd => hi d hd))
  | seq s t c c₁ c₂ _ h2 ih1 ih2 =>
    intro n
    rcases ih1 n with e | ⟨x, e, hx1, hx2⟩
    · rw [sem.eq_4, e]; simp only [CT.bind, onDone]; exact ih2 n
    · right
      have := h2.costs
      exact ⟨x, by rw [sem.eq_4, e]; rfl, by omega, by omega⟩
  | iteT C s t c c' hc _ ih =>
    intro n; rw [sem.eq_5, if_pos hc]; exact ih n
  | iteF C s t c c' hc _ ih =>
    intro n
    rcases ih n with e | ⟨x, e, hx1, hx2⟩
    · left; rw [sem.eq_5, if_neg (by simp [hc]), e]; rfl
    · right
      have := rules_jmpC_costs c'
      exact ⟨x, by rw [sem.eq_5, if_neg (by simp [hc]), e]; rfl, by omega, by omega⟩
  | loopT C s c c₁ c₂ hc h1 h2 ih1 ih2 =>
    intro n
    cases n with
    | zero =>
      right
      have := (DExec.loopT C s c c₁ c₂ hc h1 h2).costs
      exact ⟨c, sem.eq_6 .., this.1, this.2⟩
    | succ m =>
      rw [sem.eq_7, if_pos hc]
      rcases ih1 (m + 1) with e | ⟨x, e, hx1, hx2⟩
      · rw [e]; simp only [CT.bind, onDone]; exact ih2 m
      · right
        have := rules_jmpC_costs c₁
        have := h2.costs
        exact ⟨x, by rw [e]; rfl, by omega, by omega⟩
  | loopF C s c hc =>
    intro n
    cases n with
    | zero =>
      right
      have := rules_after_costs C c
      have := rules_jmpC_costs (C.after c)
      exact ⟨c, sem.eq_6 .., by omega, by omega⟩
    | succ m => left; rw [sem.eq_7, if_neg (by simp [hc])]
  | nbrS d x i s t c c' u hu _ ih =>
    intro n
    rw [sem.eq_8]
    simp only [hu]
    rcases ih n with e | ⟨y, e, hy1, hy2⟩
    · left; rw [e]; rfl
    · right
      have := rules_jmpC_costs c'
      exact ⟨y, by rw [e]; rfl, by omega, by omega⟩
  | nbrN d x i s t c c' hu _ ih =>
    intro n; rw [sem.eq_8]; simp only [hu]; exact ih n

theorem DExec.E_le {S : Stmt} {c c' : Config} (h : DExec O ξ S c c') (n : ℕ)
    (f g : Config → ENNReal) (hg : ∀ x, x.word ≤ c'.word → x.bit ≤ c'.bit → g x ≤ f c') :
    E O ξ S n f g c ≤ f c' := by
  rcases rules_dexec_shape h n with e | ⟨x, e, h1, h2⟩
  · rw [rules_E_def, e]; rfl
  · rw [rules_E_def, e]; exact hg x h1 h2

end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local MeasureTheory

theorem simA_compile_length (S : Stmt) (b : ℕ) : (S.compile b).length = S.size := by
  induction S generalizing b <;> simp [Stmt.compile, Stmt.size, *] <;> omega

theorem simA_run_add (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (init : Config)
    (t s : ℕ) : run P O ω ξ init (t + s) = run P O ω ξ (run P O ω ξ init t) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc]; simp only [run]; rw [ih]

theorem simA_exec_pc (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (i : Instr)
    (hi : instrPlain i = true) (p : ℕ) :
    exec O ω ξ { c with pc := p } i = { exec O ω ξ c i with pc := p + 1 } := by
  cases i <;> simp_all [exec, instrPlain, Config.next, Config.charge]

theorem simA_exec_omega (O : Oracle) (ω ω' : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (i : Instr)
    (hi : ∀ d, i ≠ .flip d) : exec O ω ξ c i = exec O ω' ξ c i := by
  cases i <;> first | rfl | exact absurd rfl (hi _)

theorem simA_exec_flips (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (i : Instr)
    (hi : ∀ d, i ≠ .flip d) : (exec O ω ξ c i).flips = c.flips := by
  cases i <;> simp_all [exec, instrPlain, Config.next, Config.charge, Config.branch] <;>
    split <;> simp_all [Config.next, Config.charge, Config.branch] <;> split_ifs <;> rfl

theorem simA_exec_result (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (i : Instr)
    (hi : instrPlain i = true) : (exec O ω ξ c i).result = c.result := by
  cases i <;> simp_all [exec, instrPlain, Config.next, Config.charge]

theorem simA_exec_cond (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (C : Cond)
    (tgt p : ℕ) :
    exec O ω ξ { c with pc := p } (C.instr tgt) =
      { C.after c with pc := if C.holds c then tgt else p + 1 } := by
  cases C <;> simp [exec, Cond.instr, Cond.after, Cond.holds, Cond.cw, Cond.cb, Config.branch,
    Config.next, Config.charge] <;> split_ifs <;> simp

theorem simA_exec_mono (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (i : Instr) :
    c.word ≤ (exec O ω ξ c i).word ∧ c.bit ≤ (exec O ω ξ c i).bit := by
  cases i <;> simp [exec, Config.next, Config.charge, Config.branch] <;>
    (try split) <;> (try split_ifs) <;> simp [Config.next] <;> omega

theorem simA_step_mono (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) :
    c.word ≤ (step P O ω ξ c).word ∧ c.bit ≤ (step P O ω ξ c).bit := by
  unfold step
  split
  · simp
  · split
    · simp [Config.charge]
    · exact simA_exec_mono _ _ _ _ _

theorem simA_run_mono (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (init : Config)
    {t t' : ℕ} (h : t ≤ t') :
    (run P O ω ξ init t).word ≤ (run P O ω ξ init t').word ∧
      (run P O ω ξ init t).bit ≤ (run P O ω ξ init t').bit := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | step _ ih =>
    rename_i m _
    have := simA_step_mono P O ω ξ (run P O ω ξ init m)
    exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

theorem simA_sem_ins_nf (O : Oracle) (ξ : ℕ → ℕ → Bool) (i : Instr) (hi : ∀ d, i ≠ .flip d) (n : ℕ)
    (c : Config) : sem O ξ (.ins i) n c = .leaf (.done (exec O (fun _ => false) ξ c i)) := by
  rw [sem]; exact fun d h => hi d h

theorem simA_sem_flip (O : Oracle) (ξ : ℕ → ℕ → Bool) (d n : ℕ) (c : Config) :
    sem O ξ (.ins (.flip d)) n c = .node (.leaf (.done (exec O (fun _ => true) ξ c (.flip d))))
          (.leaf (.done (exec O (fun _ => false) ξ c (.flip d)))) := by
  rw [sem]

example (O : Oracle) (ξ : ℕ → ℕ → Bool) (s t : Stmt) (n : ℕ) (c : Config) :
   sem O ξ (.seq s t) n c = (sem O ξ s n c).bind (onDone fun c' => sem O ξ t n c') := by rw [sem]
example (O : Oracle) (ξ : ℕ → ℕ → Bool) (C : Cond) (s : Stmt) (c : Config) :
   sem O ξ (.loop C s) 0 c = .leaf (.part c) := by rw [sem]
example (O : Oracle) (ξ : ℕ → ℕ → Bool) (C : Cond) (s : Stmt) (n : ℕ) (c : Config) :
   sem O ξ (.loop C s) (n+1) c = if C.holds c then
        (sem O ξ s (n + 1) (C.after c)).bind (onDone fun c' => sem O ξ (.loop C s) n (jmpC c'))
      else .leaf (.done (jmpC (C.after c))) := by rw [sem]

theorem simA_All_mono {α : Type} {p q : α → Prop} (T : CT α) (h : T.All p) (hpq : ∀ a, p a → q a) :
    T.All q := by
  induction T with
  | leaf a => exact hpq a h
  | node t e iht ihe => exact ⟨iht h.1, ihe h.2⟩

theorem simA_All_bind {α β : Type} (T : CT α) (f : α → CT β) (p : β → Prop) :
    (T.bind f).All p ↔ T.All (fun a => (f a).All p) := by
  induction T with
  | leaf a => rfl
  | node t e iht ihe => simp only [CT.bind, CT.All, iht, ihe]

theorem sem_costs (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (n : ℕ) (c : Config) :
    (sem O ξ S n c).All (fun r => match r with
      | .done c' => c.word ≤ c'.word ∧ c.bit ≤ c'.bit
      | .part c' => c.word + n ≤ c'.word ∧ c.bit + n ≤ c'.bit) := by
  induction n using Nat.strong_induction_on generalizing S c with
  | _ n ihn =>
  induction S generalizing c with
  | skip => rw [sem]; simp [CT.All]
  | ins i =>
    by_cases hf : ∃ d, i = .flip d
    · obtain ⟨d, rfl⟩ := hf
      rw [simA_sem_flip]; simp [CT.All, exec, Config.next, Config.charge]
    · push Not at hf
      rw [simA_sem_ins_nf _ _ _ hf]; exact simA_exec_mono _ _ _ _ _
  | seq s t ihs iht =>
    rw [sem, simA_All_bind]
    refine simA_All_mono _ (ihs c) ?_
    intro r hr
    cases r with
    | done c1 =>
      refine simA_All_mono _ (iht c1) ?_
      intro r2 h2
      cases r2 <;> (dsimp only at hr h2 ⊢; omega)
    | part c1 => exact hr
  | ite C s t ihs iht =>
    have ha : c.word ≤ (C.after c).word ∧ c.bit ≤ (C.after c).bit := by
      simp [Cond.after, Config.charge]
    rw [sem]; split_ifs
    · refine simA_All_mono _ (ihs _) ?_
      intro r hr; cases r <;> (dsimp only at hr ⊢; omega)
    · rw [simA_All_bind]
      refine simA_All_mono _ (iht _) ?_
      intro r hr; cases r with
      | done c1 => simp only [onDone, CT.All, jmpC, Config.charge] at hr ⊢; omega
      | part c1 => simp only [onDone, CT.All] at hr ⊢; omega
  | loop C s ihs =>
    have ha : c.word ≤ (C.after c).word ∧ c.bit ≤ (C.after c).bit := by
      simp [Cond.after, Config.charge]
    cases n with
    | zero => rw [sem]; simp [CT.All]
    | succ m =>
      rw [sem]; split_ifs
      · rw [simA_All_bind]
        refine simA_All_mono _ (ihs _) ?_
        intro r hr; cases r with
        | done c1 =>
          simp only [onDone]
          refine simA_All_mono _ (ihn m (Nat.lt_succ_self m) (.loop C s) (jmpC c1)) ?_
          intro r2 h2
          cases r2 <;> (simp only [jmpC, Config.charge] at hr h2 ⊢; omega)
        | part c1 => simp only [onDone, CT.All] at hr ⊢; omega
      · simp [CT.All, jmpC, Config.charge, Cond.after]; omega
  | nbr d x i s t ihs iht =>
    rw [sem]; split
    · rw [simA_All_bind]
      refine simA_All_mono _ (ihs _) ?_
      intro r hr; cases r with
      | done c1 => simp only [onDone, CT.All, jmpC, nbrSome, Config.charge] at hr ⊢; omega
      | part c1 => simp only [onDone, CT.All, nbrSome, Config.charge] at hr ⊢; omega
    · refine simA_All_mono _ (iht _) ?_
      intro r hr; cases r <;> (simp only [nbrNone, Config.charge] at hr ⊢; omega)

theorem walk_sem_succ (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (n : ℕ) (c c' : Config)
    (ω : ℕ → Bool) (h : ((sem O ξ S n c).walk ω).1 = .done c') :
    (sem O ξ S (n + 1) c).walk ω = (sem O ξ S n c).walk ω := by
  induction n using Nat.strong_induction_on generalizing S c c' ω with
  | _ n ihn =>
  induction S generalizing c c' ω with
  | skip => rw [sem, sem]
  | ins i =>
    by_cases hf : ∃ d, i = .flip d
    · obtain ⟨d, rfl⟩ := hf
      rw [simA_sem_flip, simA_sem_flip]
    · push Not at hf
      rw [simA_sem_ins_nf _ _ _ hf, simA_sem_ins_nf _ _ _ hf]
  | seq s t ihs iht =>
    rw [sem] at h; rw [sem, sem, CT.walk_bind, CT.walk_bind]; rw [CT.walk_bind] at h
    rcases hr : (sem O ξ s n c).walk ω with ⟨r1, k1⟩
    rw [hr] at h
    cases r1 with
    | part c1 => simp [onDone, CT.walk] at h
    | done c1 =>
      rw [ihs c c1 ω (by rw [hr]), hr]
      simp only [onDone] at h ⊢
      rw [iht c1 c' _ h]
  | ite C s t ihs iht =>
    rw [sem] at h; rw [sem, sem]; split_ifs at h ⊢
    · exact ihs _ _ _ h
    · rw [CT.walk_bind] at h; rw [CT.walk_bind, CT.walk_bind]
      rcases hr : (sem O ξ t n (C.after c)).walk ω with ⟨r1, k1⟩
      rw [hr] at h
      cases r1 with
      | part c1 => simp [onDone, CT.walk] at h
      | done c1 => rw [iht _ c1 ω (by rw [hr]), hr]
  | loop C s ihs =>
    cases n with
    | zero => rw [sem] at h; simp [CT.walk] at h
    | succ m =>
      rw [sem] at h; rw [sem, sem]; split_ifs at h ⊢
      · rw [CT.walk_bind] at h; rw [CT.walk_bind, CT.walk_bind]
        rcases hr : (sem O ξ s (m + 1) (C.after c)).walk ω with ⟨r1, k1⟩
        rw [hr] at h
        cases r1 with
        | part c1 => simp [onDone, CT.walk] at h
        | done c1 =>
          rw [ihs _ c1 ω (by rw [hr]), hr]
          simp only [onDone] at h ⊢
          rw [ihn m (Nat.lt_succ_self m) _ _ c' _ h]
      · rfl
  | nbr d x i s t ihs iht =>
    rw [sem] at h; rw [sem, sem]
    cases hN : O.neighbor (c.L x) (c.A i) with
    | none => simp only [hN] at h ⊢; exact iht _ _ _ h
    | some u =>
      simp only [hN] at h ⊢
      rw [CT.walk_bind] at h; rw [CT.walk_bind, CT.walk_bind]
      rcases hr : (sem O ξ s n (nbrSome d x i u c)).walk ω with ⟨r1, k1⟩
      rw [hr] at h
      cases r1 with
      | part c1 => simp [onDone, CT.walk] at h
      | done c1 => rw [ihs _ c1 ω (by rw [hr]), hr]

theorem simA_run1 (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (p : ℕ)
    (ins : Instr) (hc : c.result = none) (hp : P[p]? = some ins) :
    run P O ω ξ { c with pc := p } 1 = exec O ω ξ { c with pc := p } ins := by
  simp [run, step, hc, hp]

theorem simA_exec_jmp (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (p tgt : ℕ) :
    exec O ω ξ { c with pc := p } (.jmp tgt) = { jmpC c with pc := tgt } := rfl

theorem simA_pc_eq {c : Config} {p q : ℕ} (h : p = q) : { c with pc := p } = { c with pc := q } :=
  h ▸ rfl

theorem simA_hP_seq {P : Program} {b : ℕ} {s t : Stmt}
    (hP : ∀ j < (Stmt.seq s t).size, P[b + j]? = ((Stmt.seq s t).compile b)[j]?) :
    (∀ j < s.size, P[b + j]? = (s.compile b)[j]?) ∧
      (∀ j < t.size, P[b + s.size + j]? = (t.compile (b + s.size))[j]?) := by
  constructor
  · intro j hj
    rw [hP j (by simp only [Stmt.size]; omega)]
    simp only [Stmt.compile]
    rw [List.getElem?_append_left (by rw [simA_compile_length]; omega)]
  · intro j hj
    rw [Nat.add_assoc, hP _ (by simp only [Stmt.size]; omega)]
    simp [Stmt.compile, List.getElem?_append_right, simA_compile_length]

theorem simA_gl {α : Type} (l₁ l₂ : List α) (j k : ℕ) (h : k = l₁.length + j) :
    (l₁ ++ l₂)[k]? = l₂[j]? := by
  subst h; simp [List.getElem?_append_right]

theorem simA_gc {α : Type} (a : α) (l : List α) (j k : ℕ) (h : k = j + 1) :
    (a :: l)[k]? = l[j]? := by
  subst h; simp

theorem simA_hP_ite {P : Program} {b : ℕ} {C : Cond} {s t : Stmt}
    (hP : ∀ j < (Stmt.ite C s t).size, P[b + j]? = ((Stmt.ite C s t).compile b)[j]?) :
    P[b]? = some (C.instr (b + 2 + t.size)) ∧
      P[b + 1 + t.size]? = some (.jmp (b + 2 + t.size + s.size)) ∧
      (∀ j < t.size, P[b + 1 + j]? = (t.compile (b + 1))[j]?) ∧
      (∀ j < s.size, P[b + 2 + t.size + j]? = (s.compile (b + 2 + t.size))[j]?) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hP 0 (by simp only [Stmt.size]; omega); simpa [Stmt.compile] using this
  · have := hP (1 + t.size) (by simp only [Stmt.size]; omega)
    rw [← Nat.add_assoc] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [simA_gc _ _ (t.size), simA_gl (t.compile (b + 1)) _ 0]
    all_goals first | rfl | omega | (simp only [simA_compile_length]; omega)
  · intro j hj
    have := hP (1 + j) (by simp only [Stmt.size]; omega)
    rw [← Nat.add_assoc] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [simA_gc _ _ j, List.getElem?_append_left (l₁ := t.compile (b + 1)) (by rw [simA_compile_length]; omega)]
    all_goals first | rfl | omega
  · intro j hj
    have := hP (2 + t.size + j) (by simp only [Stmt.size]; omega)
    rw [show b + (2 + t.size + j) = b + 2 + t.size + j by omega] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [simA_gc _ _ (t.size + 1 + j), simA_gl (t.compile (b + 1)) _ (1 + j),
      simA_gc _ _ j]
    all_goals first | rfl | omega | (simp only [simA_compile_length]; omega)

theorem simA_hP_loop {P : Program} {b : ℕ} {C : Cond} {s : Stmt}
    (hP : ∀ j < (Stmt.loop C s).size, P[b + j]? = ((Stmt.loop C s).compile b)[j]?) :
    P[b]? = some (C.instr (b + 2)) ∧
      P[b + 1]? = some (.jmp (b + 3 + s.size)) ∧
      P[b + 2 + s.size]? = some (.jmp b) ∧
      (∀ j < s.size, P[b + 2 + j]? = (s.compile (b + 2))[j]?) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hP 0 (by simp only [Stmt.size]; omega); simpa [Stmt.compile] using this
  · have := hP 1 (by simp only [Stmt.size]; omega); simpa [Stmt.compile] using this
  · have := hP (2 + s.size) (by simp only [Stmt.size]; omega)
    rw [← Nat.add_assoc] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.cons_append, List.nil_append]
    rw [simA_gc _ _ (1 + s.size), simA_gc _ _ (s.size),
      simA_gl (s.compile (b + 2)) _ 0]
    all_goals first | rfl | omega | (simp only [simA_compile_length]; omega)
  · intro j hj
    have := hP (2 + j) (by simp only [Stmt.size]; omega)
    rw [← Nat.add_assoc] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.cons_append, List.nil_append]
    rw [simA_gc _ _ (1 + j), simA_gc _ _ j,
      List.getElem?_append_left (l₁ := s.compile (b + 2)) (by rw [simA_compile_length]; omega)]
    all_goals first | rfl | omega

theorem simA_hP_nbr {P : Program} {b d x i : ℕ} {s t : Stmt}
    (hP : ∀ j < (Stmt.nbr d x i s t).size, P[b + j]? = ((Stmt.nbr d x i s t).compile b)[j]?) :
    P[b]? = some (.neighbor d x i (b + 2 + s.size)) ∧
      P[b + 1 + s.size]? = some (.jmp (b + 2 + s.size + t.size)) ∧
      (∀ j < s.size, P[b + 1 + j]? = (s.compile (b + 1))[j]?) ∧
      (∀ j < t.size, P[b + 2 + s.size + j]? = (t.compile (b + 2 + s.size))[j]?) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hP 0 (by simp only [Stmt.size]; omega); simpa [Stmt.compile] using this
  · have := hP (1 + s.size) (by simp only [Stmt.size]; omega)
    rw [← Nat.add_assoc] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [simA_gc _ _ (s.size), simA_gl (s.compile (b + 1)) _ 0]
    all_goals first | rfl | omega | (simp only [simA_compile_length]; omega)
  · intro j hj
    have := hP (1 + j) (by simp only [Stmt.size]; omega)
    rw [← Nat.add_assoc] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [simA_gc _ _ j, List.getElem?_append_left (l₁ := s.compile (b + 1)) (by rw [simA_compile_length]; omega)]
    all_goals first | rfl | omega
  · intro j hj
    have := hP (2 + s.size + j) (by simp only [Stmt.size]; omega)
    rw [show b + (2 + s.size + j) = b + 2 + s.size + j by omega] at this; rw [this]
    simp only [Stmt.compile, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [simA_gc _ _ (s.size + 1 + j), simA_gl (s.compile (b + 1)) _ (1 + j),
      simA_gc _ _ j]
    all_goals first | rfl | omega | (simp only [simA_compile_length]; omega)

theorem simA_exec_omega' (O : Oracle) (ω ω' : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config) (i : Instr)
    (h : ω c.flips = ω' c.flips) : exec O ω ξ c i = exec O ω' ξ c i := by
  cases i <;> first | rfl | simp only [exec, h]

theorem simA_exec_nbr_some (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config)
    (d x i tgt p u : ℕ) (hN : O.neighbor (c.L x) (c.A i) = some u) :
    exec O ω ξ { c with pc := p } (.neighbor d x i tgt) = { nbrSome d x i u c with pc := p + 1 } := by
  simp only [exec, hN]; rfl

theorem simA_exec_nbr_none (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (c : Config)
    (d x i tgt p : ℕ) (hN : O.neighbor (c.L x) (c.A i) = none) :
    exec O ω ξ { c with pc := p } (.neighbor d x i tgt) = { nbrNone x i c with pc := tgt } := by
  simp only [exec, hN]; rfl

theorem sim (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (P : Program)
    (b : ℕ) (hP : ∀ j < S.size, P[b + j]? = (S.compile b)[j]?) (n : ℕ) (c : Config)
    (hc : c.result = none) (ω : ℕ → Bool) :
    ((sem O ξ S n c).walk (fun j => ω (c.flips + j))).1.cfg.flips =
        c.flips + ((sem O ξ S n c).walk (fun j => ω (c.flips + j))).2 ∧
      ((sem O ξ S n c).walk (fun j => ω (c.flips + j))).1.cfg.result = none ∧
      match ((sem O ξ S n c).walk (fun j => ω (c.flips + j))).1 with
      | .done c' => ∃ t, run P O ω ξ { c with pc := b } t = { c' with pc := b + S.size }
      | .part c' => ∃ t p, run P O ω ξ { c with pc := b } t = { c' with pc := p } := by
  induction n using Nat.strong_induction_on generalizing S b c with
  | _ n ihn =>
  induction S generalizing b c with
  | skip =>
    rw [sem]; simp only [CT.walk, Res.cfg]
    exact ⟨rfl, hc, 0, simA_pc_eq (by simp [Stmt.size])⟩
  | ins i =>
    simp only [Stmt.WF] at hS
    have h0 : P[b]? = some i := by
      have := hP 0 (by simp only [Stmt.size]; omega); simpa [Stmt.compile] using this
    have hrun := simA_run1 P O ω ξ c b _ hc h0
    rw [simA_exec_pc _ _ _ _ _ hS] at hrun
    by_cases hf : ∃ d, i = .flip d
    · obtain ⟨d, rfl⟩ := hf
      rw [simA_sem_flip]
      cases hb : ω c.flips
      · simp only [CT.walk, Nat.add_zero, hb, Res.cfg]
        refine ⟨by simp [exec, Config.next, Config.charge], by simpa [exec, Config.next, Config.charge] using hc, 1, ?_⟩
        rw [hrun, simA_exec_omega' O ω (fun _ => false) ξ c _ hb]; rfl
      · simp only [CT.walk, Nat.add_zero, hb, Res.cfg, if_true]
        refine ⟨by simp [exec, Config.next, Config.charge], by simpa [exec, Config.next, Config.charge] using hc, 1, ?_⟩
        rw [hrun, simA_exec_omega' O ω (fun _ => true) ξ c _ hb]; rfl
    · push Not at hf
      rw [simA_sem_ins_nf _ _ _ hf]
      simp only [CT.walk, Nat.add_zero, Res.cfg]
      refine ⟨simA_exec_flips _ _ _ _ _ hf, by rw [simA_exec_result _ _ _ _ _ hS]; exact hc, 1, ?_⟩
      rw [hrun, simA_exec_omega O ω (fun _ => false) ξ c _ hf]; rfl
  | seq s t ihs iht =>
    simp only [Stmt.WF, Bool.and_eq_true] at hS
    obtain ⟨hPs, hPt⟩ := simA_hP_seq hP
    rw [sem, CT.walk_bind]
    obtain ⟨hf1, hr1, hm1⟩ := ihs hS.1 b hPs c hc
    rcases hw : (sem O ξ s n c).walk (fun j => ω (c.flips + j)) with ⟨r1, k1⟩
    rw [hw] at hf1 hr1 hm1
    cases r1 with
    | part c1 =>
      simp only [onDone, CT.walk, Res.cfg] at hf1 hr1 hm1 ⊢
      exact ⟨hf1, hr1, hm1⟩
    | done c1 =>
      simp only [onDone, Res.cfg] at hf1 hr1 hm1 ⊢
      have hσ : (fun j => ω (c.flips + (k1 + j))) = (fun j => ω (c1.flips + j)) := by
        funext j; rw [hf1, Nat.add_assoc]
      rw [hσ]
      obtain ⟨hf2, hr2, hm2⟩ := iht hS.2 (b + s.size) hPt c1 hr1
      rcases hw2 : (sem O ξ t n c1).walk (fun j => ω (c1.flips + j)) with ⟨r2, k2⟩
      rw [hw2] at hf2 hr2 hm2
      obtain ⟨t1, ht1⟩ := hm1
      cases r2 with
      | done c2 =>
        simp only [Res.cfg] at hf2 hr2 hm2 ⊢
        refine ⟨by rw [hf2, hf1, Nat.add_assoc], hr2, ?_⟩
        obtain ⟨t2, ht2⟩ := hm2
        exact ⟨t1 + t2, by rw [simA_run_add, ht1, ht2]; exact simA_pc_eq (by simp only [Stmt.size]; omega)⟩
      | part c2 =>
        simp only [Res.cfg] at hf2 hr2 hm2 ⊢
        refine ⟨by rw [hf2, hf1, Nat.add_assoc], hr2, ?_⟩
        obtain ⟨t2, p, ht2⟩ := hm2
        exact ⟨t1 + t2, p, by rw [simA_run_add, ht1, ht2]⟩
  | ite C s t ihs iht =>
    simp only [Stmt.WF, Bool.and_eq_true] at hS
    obtain ⟨h0, hj, hPt, hPs⟩ := simA_hP_ite hP
    have hrun1 := simA_run1 P O ω ξ c b _ hc h0
    rw [simA_exec_cond] at hrun1
    have hca : (C.after c).result = none := hc
    have hcf : (C.after c).flips = c.flips := rfl
    rw [sem]
    split_ifs with hC
    · simp only [hC, if_true] at hrun1
      obtain ⟨hf1, hr1, hm1⟩ := ihs hS.1 (b + 2 + t.size) hPs (C.after c) hca
      rw [show (fun j => ω (c.flips + j)) = (fun j => ω ((C.after c).flips + j)) from rfl]
      refine ⟨hf1, hr1, ?_⟩
      rcases hw : (sem O ξ s n (C.after c)).walk (fun j => ω ((C.after c).flips + j)) with ⟨r1, k1⟩
      rw [hw] at hm1
      cases r1 with
      | done c1 =>
        obtain ⟨t1, ht1⟩ := hm1
        exact ⟨1 + t1, by rw [simA_run_add, hrun1, ht1]; exact simA_pc_eq (by simp only [Stmt.size]; omega)⟩
      | part c1 =>
        obtain ⟨t1, p, ht1⟩ := hm1
        exact ⟨1 + t1, p, by rw [simA_run_add, hrun1, ht1]⟩
    · simp only [hC, Bool.false_eq_true, if_false] at hrun1
      rw [CT.walk_bind]
      obtain ⟨hf1, hr1, hm1⟩ := iht hS.2 (b + 1) hPt (C.after c) hca
      rw [show (fun j => ω (c.flips + j)) = (fun j => ω ((C.after c).flips + j)) from rfl]
      rcases hw : (sem O ξ t n (C.after c)).walk (fun j => ω ((C.after c).flips + j)) with ⟨r1, k1⟩
      rw [hw] at hf1 hr1 hm1
      cases r1 with
      | done c1 =>
        simp only [onDone, CT.walk, Res.cfg] at hf1 hr1 hm1 ⊢
        obtain ⟨t1, ht1⟩ := hm1
        refine ⟨hf1, hr1, 1 + t1 + 1, ?_⟩
        rw [simA_run_add, simA_run_add, hrun1, ht1, simA_run1 _ _ _ _ _ _ _ hr1 hj, simA_exec_jmp]
        exact simA_pc_eq (by simp only [Stmt.size]; omega)
      | part c1 =>
        simp only [onDone, CT.walk, Res.cfg] at hf1 hr1 hm1 ⊢
        obtain ⟨t1, p, ht1⟩ := hm1
        exact ⟨hf1, hr1, 1 + t1, p, by rw [simA_run_add, hrun1, ht1]⟩
  | loop C s ihs =>
    simp only [Stmt.WF] at hS
    obtain ⟨h0, h1, h2, hPs⟩ := simA_hP_loop hP
    have hrun1 := simA_run1 P O ω ξ c b _ hc h0
    rw [simA_exec_cond] at hrun1
    have hca : (C.after c).result = none := hc
    have hcf : (C.after c).flips = c.flips := rfl
    cases n with
    | zero =>
      rw [sem]; simp only [CT.walk, Res.cfg]
      exact ⟨rfl, hc, 0, b, rfl⟩
    | succ m =>
      rw [sem]; split_ifs with hC
      · simp only [hC, if_true] at hrun1
        rw [CT.walk_bind]
        obtain ⟨hf1, hr1, hm1⟩ := ihs hS (b + 2) hPs (C.after c) hca
        rw [show (fun j => ω (c.flips + j)) = (fun j => ω ((C.after c).flips + j)) from rfl]
        rcases hw : (sem O ξ s (m + 1) (C.after c)).walk (fun j => ω ((C.after c).flips + j))
          with ⟨r1, k1⟩
        rw [hw] at hf1 hr1 hm1
        cases r1 with
        | part c1 =>
          simp only [onDone, CT.walk, Res.cfg] at hf1 hr1 hm1 ⊢
          obtain ⟨t1, p, ht1⟩ := hm1
          exact ⟨hf1, hr1, 1 + t1, p, by rw [simA_run_add, hrun1, ht1]⟩
        | done c1 =>
          simp only [onDone, Res.cfg] at hf1 hr1 hm1 ⊢
          obtain ⟨t1, ht1⟩ := hm1
          have hσ : (fun j => ω (c.flips + (k1 + j))) = (fun j => ω ((jmpC c1).flips + j)) := by
            funext j; rw [show (jmpC c1).flips = c1.flips from rfl, hf1, Nat.add_assoc]; rfl
          rw [hσ]
          have hjr : (jmpC c1).result = none := hr1
          obtain ⟨hf2, hr2, hm2⟩ := ihn m (Nat.lt_succ_self m) (.loop C s) hS b hP (jmpC c1) hjr
          rcases hw2 : (sem O ξ (.loop C s) m (jmpC c1)).walk (fun j => ω ((jmpC c1).flips + j))
            with ⟨r2, k2⟩
          rw [hw2] at hf2 hr2 hm2
          have hrun2 : run P O ω ξ { c with pc := b } (1 + t1 + 1) = { jmpC c1 with pc := b } := by
            rw [simA_run_add, simA_run_add, hrun1, ht1, simA_run1 _ _ _ _ _ _ _ hr1 h2, simA_exec_jmp]
          cases r2 with
          | done c2 =>
            simp only [Res.cfg] at hf2 hr2 hm2 ⊢
            refine ⟨by rw [hf2, show (jmpC c1).flips = c1.flips from rfl, hf1, Nat.add_assoc]; rfl, hr2, ?_⟩
            obtain ⟨t2, ht2⟩ := hm2
            exact ⟨1 + t1 + 1 + t2, by rw [simA_run_add, hrun2, ht2]⟩
          | part c2 =>
            simp only [Res.cfg] at hf2 hr2 hm2 ⊢
            refine ⟨by rw [hf2, show (jmpC c1).flips = c1.flips from rfl, hf1, Nat.add_assoc]; rfl, hr2, ?_⟩
            obtain ⟨t2, p, ht2⟩ := hm2
            exact ⟨1 + t1 + 1 + t2, p, by rw [simA_run_add, hrun2, ht2]⟩
      · simp only [hC, Bool.false_eq_true, if_false] at hrun1
        simp only [CT.walk, Res.cfg]
        refine ⟨rfl, hc, 1 + 1, ?_⟩
        rw [simA_run_add, hrun1, simA_run1 _ _ _ _ _ _ _ hca h1, simA_exec_jmp]
        exact simA_pc_eq (by simp only [Stmt.size]; omega)
  | nbr d x i s t ihs iht =>
    simp only [Stmt.WF, Bool.and_eq_true] at hS
    obtain ⟨h0, hj, hPs, hPt⟩ := simA_hP_nbr hP
    have hrun1 := simA_run1 P O ω ξ c b _ hc h0
    rw [sem]
    cases hN : O.neighbor (c.L x) (c.A i) with
    | none =>
      simp only
      rw [simA_exec_nbr_none _ _ _ _ _ _ _ _ _ hN] at hrun1
      obtain ⟨hf1, hr1, hm1⟩ := iht hS.2 (b + 2 + s.size) hPt (nbrNone x i c) hc
      rw [show (fun j => ω (c.flips + j)) = (fun j => ω ((nbrNone x i c).flips + j)) from rfl]
      refine ⟨hf1, hr1, ?_⟩
      rcases hw : (sem O ξ t n (nbrNone x i c)).walk (fun j => ω ((nbrNone x i c).flips + j))
        with ⟨r1, k1⟩
      rw [hw] at hm1
      cases r1 with
      | done c1 =>
        obtain ⟨t1, ht1⟩ := hm1
        exact ⟨1 + t1, by rw [simA_run_add, hrun1, ht1]; exact simA_pc_eq (by simp only [Stmt.size]; omega)⟩
      | part c1 =>
        obtain ⟨t1, p, ht1⟩ := hm1
        exact ⟨1 + t1, p, by rw [simA_run_add, hrun1, ht1]⟩
    | some u =>
      simp only
      rw [simA_exec_nbr_some _ _ _ _ _ _ _ _ _ _ hN] at hrun1
      rw [CT.walk_bind]
      obtain ⟨hf1, hr1, hm1⟩ := ihs hS.1 (b + 1) hPs (nbrSome d x i u c) hc
      rw [show (fun j => ω (c.flips + j)) = (fun j => ω ((nbrSome d x i u c).flips + j)) from rfl]
      rcases hw : (sem O ξ s n (nbrSome d x i u c)).walk (fun j => ω ((nbrSome d x i u c).flips + j))
        with ⟨r1, k1⟩
      rw [hw] at hf1 hr1 hm1
      cases r1 with
      | done c1 =>
        simp only [onDone, CT.walk, Res.cfg] at hf1 hr1 hm1 ⊢
        obtain ⟨t1, ht1⟩ := hm1
        refine ⟨hf1, hr1, 1 + t1 + 1, ?_⟩
        rw [simA_run_add, simA_run_add, hrun1, ht1, simA_run1 _ _ _ _ _ _ _ hr1 hj, simA_exec_jmp]
        exact simA_pc_eq (by simp only [Stmt.size]; omega)
      | part c1 =>
        simp only [onDone, CT.walk, Res.cfg] at hf1 hr1 hm1 ⊢
        obtain ⟨t1, p, ht1⟩ := hm1
        exact ⟨hf1, hr1, 1 + t1, p, by rw [simA_run_add, hrun1, ht1]⟩

theorem simB_All_walk {α : Type} (T : CT α) (p : α → Prop) (h : T.All p) (ω : ℕ → Bool) :
    p (T.walk ω).1 := by
  induction T generalizing ω with
  | leaf a => exact h
  | node t e iht ihe =>
    cases hb : ω 0
    · simp only [CT.walk, hb, Bool.false_eq_true, if_false]; exact ihe h.2 _
    · simp only [CT.walk, hb, if_true]; exact iht h.1 _

theorem simB_done_mono (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (c : Config) (ω : ℕ → Bool)
    (n : ℕ) (c' : Config) (h : ((sem O ξ S n c).walk ω).1 = .done c') :
    ∀ m, n ≤ m → ((sem O ξ S m c).walk ω).1 = .done c' := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [walk_sem_succ O ξ S m c c' ω ih, ih]

theorem simB_hP0 (S : Stmt) (out : ℕ) :
    ∀ j < S.size, (mkProg S out)[0 + j]? = (S.compile 0)[j]? := by
  intro j hj
  rw [Nat.zero_add, mkProg,
    List.getElem?_append_left (by rw [simA_compile_length]; exact hj)]

theorem simB_tail (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool) (S : Stmt) (out : ℕ) (c0 : Config)
    (t : ℕ) (c' : Config) (hr : c'.result = none)
    (ht : run (mkProg S out) O ω ξ c0 t = { c' with pc := S.size }) :
    (run (mkProg S out) O ω ξ c0 (t + 2)).result = some (decide (c'.N out ≠ 0)) ∧
      (run (mkProg S out) O ω ξ c0 (t + 2)).word = c'.word + tailW out c' ∧
      (run (mkProg S out) O ω ξ c0 (t + 2)).bit = c'.bit + tailB out c' := by
  have e1 : (mkProg S out)[S.size]? = some (.njz out (S.size + 2)) := by
    simp [mkProg, List.getElem?_append_right, simA_compile_length]
  have e2 : (mkProg S out)[S.size + 1]? = some (.halt true) := by
    simp [mkProg, List.getElem?_append_right, simA_compile_length]
  have e3 : (mkProg S out)[S.size + 2]? = some (.halt false) := by
    simp [mkProg, List.getElem?_append_right, simA_compile_length]
  simp only [run]; rw [ht]
  by_cases hN : c'.N out = 0
  · simp [step, hr, e1, e3, exec, Config.branch, hN, Config.charge, tailW, tailB]
  · simp [step, hr, e1, e2, exec, Config.branch, hN, Config.charge, Config.next, tailW, tailB]
    omega

theorem simB_outcome_of (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool)
    (init : Config) (T : ℕ) (v : Bool) (hT : (run P O ω ξ init T).result = some v) :
    outcome P O ω ξ init = some v := by
  have h : ∃ t, (run P O ω ξ init t).result.isSome := ⟨T, by simp [hT]⟩
  unfold outcome finalConfig
  rw [dif_pos h]
  simp only [Option.bind_some]
  have hle := Nat.find_min' h (show (run P O ω ξ init T).result.isSome from by simp [hT])
  have := run_halted P O ω ξ init (Nat.find h) (T - Nat.find h) (Nat.find_spec h)
  rw [Nat.add_sub_cancel' hle] at this
  rw [← this, hT]

theorem simB_outcome_none (P : Program) (O : Oracle) (ω : ℕ → Bool) (ξ : ℕ → ℕ → Bool)
    (init : Config) (h : ∀ T, (run P O ω ξ init T).result = none) :
    outcome P O ω ξ init = none := by
  unfold outcome finalConfig
  rw [dif_neg (by simp [h])]
  rfl

theorem simB_meas (T : CT Res) (h : Res → ENNReal) : Measurable (fun ω => h (T.walk ω).1) :=
  fun s _ => CT.measurable_walk_fst T (fun r => h r ∈ s)

theorem simB_top (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (out : ℕ)
    (c0 : Config) (h0 : c0.pc = 0) (hr : c0.result = none) (hf : c0.flips = 0) (n : ℕ)
    (ω : ℕ → Bool) :
    ((sem O ξ S n c0).walk ω).1.cfg.result = none ∧
      match ((sem O ξ S n c0).walk ω).1 with
      | .done c' => ∃ t, run (mkProg S out) O ω ξ c0 t = { c' with pc := S.size }
      | .part c' => ∃ t p, run (mkProg S out) O ω ξ c0 t = { c' with pc := p } := by
  have hc0 : { c0 with pc := 0 } = c0 := by cases c0; simp_all
  have := (sim O ξ S hS (mkProg S out) 0 (simB_hP0 S out) n c0 hr ω).2
  rw [hc0] at this
  simp only [hf, Nat.zero_add] at this
  exact this

theorem simB_done (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (out : ℕ)
    (c0 : Config) (h0 : c0.pc = 0) (hr : c0.result = none) (hf : c0.flips = 0) (n : ℕ)
    (ω : ℕ → Bool) (c' : Config) (hw : ((sem O ξ S n c0).walk ω).1 = .done c') :
    outcome (mkProg S out) O ω ξ c0 = some (decide (c'.N out ≠ 0)) ∧
      ∀ T, (run (mkProg S out) O ω ξ c0 T).word ≤ c'.word + tailW out c' ∧
        (run (mkProg S out) O ω ξ c0 T).bit ≤ c'.bit + tailB out c' := by
  have h := simB_top O ξ S hS out c0 h0 hr hf n ω
  rw [hw] at h
  obtain ⟨hr', t, ht⟩ := h
  obtain ⟨ho, hw', hb'⟩ := simB_tail O ω ξ S out c0 t c' hr' ht
  refine ⟨simB_outcome_of _ _ _ _ _ _ _ ho, fun T => ?_⟩
  rcases le_total T (t + 2) with hT | hT
  · have := simA_run_mono (mkProg S out) O ω ξ c0 hT
    omega
  · have := run_halted (mkProg S out) O ω ξ c0 (t + 2) (T - (t + 2)) (by simp [ho])
    rw [Nat.add_sub_cancel' hT] at this
    rw [this]; omega

theorem simB_part_ge (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (n : ℕ) (c0 : Config)
    (ω : ℕ → Bool) (c' : Config) (hw : ((sem O ξ S n c0).walk ω).1 = .part c') :
    c0.word + n ≤ c'.word ∧ c0.bit + n ≤ c'.bit := by
  have := simB_All_walk _ _ (sem_costs O ξ S n c0) ω
  rw [hw] at this; exact this

theorem simB_never (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (out : ℕ)
    (c0 : Config) (h0 : c0.pc = 0) (hr : c0.result = none) (hf : c0.flips = 0)
    (ω : ℕ → Bool) (hd : ∀ n c', ((sem O ξ S n c0).walk ω).1 ≠ .done c') :
    outcome (mkProg S out) O ω ξ c0 = none := by
  apply simB_outcome_none
  intro T
  by_contra hT
  have hTs : (run (mkProg S out) O ω ξ c0 T).result.isSome := by
    cases h : (run (mkProg S out) O ω ξ c0 T).result <;> simp_all
  set n := (run (mkProg S out) O ω ξ c0 T).word + 1 with hn
  rcases hw : ((sem O ξ S n c0).walk ω).1 with c' | c'
  · exact hd n c' hw
  have hge := (simB_part_ge O ξ S n c0 ω c' hw).1
  have h := simB_top O ξ S hS out c0 h0 hr hf n ω
  rw [hw] at h
  obtain ⟨hr', t, p, ht⟩ := h
  rcases le_total T t with hTt | hTt
  · have := run_halted (mkProg S out) O ω ξ c0 T (t - T) hTs
    rw [Nat.add_sub_cancel' hTt, ht] at this
    have h2 := congrArg Config.result this
    simp only [Res.cfg] at hr'
    rw [show ({ c' with pc := p } : Config).result = c'.result from rfl, hr'] at h2
    rw [← h2] at hTs; simp at hTs
  · have := (simA_run_mono (mkProg S out) O ω ξ c0 hTt).1
    rw [ht] at this
    change c'.word ≤ _ at this
    omega

theorem top_outcome (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (out : ℕ)
    (c0 : Config) (h0 : c0.pc = 0) (hr : c0.result = none) (hf : c0.flips = 0) (b : Bool) :
    fairMeasure {ω | outcome (mkProg S out) O ω ξ c0 = some b} =
      ⨆ n, E O ξ S n (fun c' => if decide (c'.N out ≠ 0) = b then 1 else 0) 0 c0 := by
  set f : Res → ENNReal := fun r => match r with
    | .done c' => (fun c' => if decide (c'.N out ≠ 0) = b then 1 else 0) c'
    | .part c' => (0 : Config → ENNReal) c' with hfdef
  have hE : ∀ n, E O ξ S n (fun c' => if decide (c'.N out ≠ 0) = b then 1 else 0) 0 c0 =
      ∫⁻ ω, f ((sem O ξ S n c0).walk ω).1 ∂fairMeasure := fun n => by
    unfold E; rw [← CT.lintegral_walk]; try rfl
  have hmono : Monotone (fun n ω => f ((sem O ξ S n c0).walk ω).1) := by
    apply monotone_nat_of_le_succ; intro n ω
    dsimp only
    rcases hw : ((sem O ξ S n c0).walk ω).1 with c' | c'
    · rw [walk_sem_succ O ξ S n c0 c' ω hw, hw]
    · simp [hfdef]
  have hpt : ∀ ω, (⨆ n, f ((sem O ξ S n c0).walk ω).1) =
      {ω | outcome (mkProg S out) O ω ξ c0 = some b}.indicator 1 ω := by
    intro ω
    by_cases hd : ∃ n c', ((sem O ξ S n c0).walk ω).1 = .done c'
    · obtain ⟨n, c', hw⟩ := hd
      have ho := (simB_done O ξ S hS out c0 h0 hr hf n ω c' hw).1
      have hsup : (⨆ m, f ((sem O ξ S m c0).walk ω).1) = f (.done c') := by
        apply le_antisymm
        · refine iSup_le fun m => ?_
          have := hmono (le_max_left m n) ω
          simp only at this
          rwa [simB_done_mono O ξ S c0 ω n c' hw _ (le_max_right m n)] at this
        · exact le_iSup_of_le n (by rw [hw])
      rw [hsup]
      simp only [hfdef, Set.indicator, Set.mem_ofPred_eq, ho, Option.some.injEq]
      split_ifs <;> simp
    · push Not at hd
      have ho := simB_never O ξ S hS out c0 h0 hr hf ω hd
      have : ∀ m, f ((sem O ξ S m c0).walk ω).1 = 0 := by
        intro m
        rcases hw : ((sem O ξ S m c0).walk ω).1 with c' | c'
        · exact absurd hw (hd m c')
        · simp [hfdef]
      simp [this, Set.indicator, ho]
  have hmeas : MeasurableSet {ω | outcome (mkProg S out) O ω ξ c0 = some b} :=
    measurableSet_outcome _ _ _ _ _
  calc fairMeasure {ω | outcome (mkProg S out) O ω ξ c0 = some b}
      = ∫⁻ ω, {ω | outcome (mkProg S out) O ω ξ c0 = some b}.indicator 1 ω ∂fairMeasure :=
        (lintegral_indicator_one hmeas).symm
    _ = ∫⁻ ω, ⨆ n, f ((sem O ξ S n c0).walk ω).1 ∂fairMeasure := by
        congr 1; funext ω; rw [hpt]
    _ = ⨆ n, ∫⁻ ω, f ((sem O ξ S n c0).walk ω).1 ∂fairMeasure :=
        lintegral_iSup (fun n => simB_meas _ _) hmono
    _ = _ := by simp only [hE]

theorem simB_work (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (out : ℕ)
    (c0 : Config) (h0 : c0.pc = 0) (hr : c0.result = none) (hf : c0.flips = 0)
    (proj tail : Config → ℕ)
    (hproj : (proj = Config.word ∧ tail = tailW out) ∨ (proj = Config.bit ∧ tail = tailB out)) :
    ∫⁻ ω, (⨆ t, (proj (run (mkProg S out) O ω ξ c0 t) : ENNReal)) ∂fairMeasure ≤
      ⨆ n, E O ξ S n (fun c' => ((proj c' + tail c' : ℕ) : ENNReal))
        (fun c' => (proj c' : ENNReal)) c0 := by
  have F2 : ∀ n c' ω, ((sem O ξ S n c0).walk ω).1 = .part c' → n ≤ proj c' := by
    intro n c' ω hw
    have := simB_part_ge O ξ S n c0 ω c' hw
    rcases hproj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have F3 : ∀ n c' ω, ((sem O ξ S n c0).walk ω).1 = .done c' →
      ∀ T, proj (run (mkProg S out) O ω ξ c0 T) ≤ proj c' + tail c' := by
    intro n c' ω hw T
    have := (simB_done O ξ S hS out c0 h0 hr hf n ω c' hw).2 T
    rcases hproj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this.1
    · exact this.2
  set h : Res → ENNReal := fun r => match r with
    | .done c' => (fun c' => ((proj c' + tail c' : ℕ) : ENNReal)) c'
    | .part c' => (fun c' => (proj c' : ENNReal)) c' with hhdef
  have hE : ∀ n, E O ξ S n (fun c' => ((proj c' + tail c' : ℕ) : ENNReal))
      (fun c' => (proj c' : ENNReal)) c0 = ∫⁻ ω, h ((sem O ξ S n c0).walk ω).1 ∂fairMeasure :=
    fun n => by unfold E; rw [← CT.lintegral_walk]; try rfl
  have hpt : ∀ ω, (⨆ t, (proj (run (mkProg S out) O ω ξ c0 t) : ENNReal)) ≤
      ⨆ n, ⨅ m ≥ n, h ((sem O ξ S m c0).walk ω).1 := by
    intro ω
    by_cases hd : ∃ n c', ((sem O ξ S n c0).walk ω).1 = .done c'
    · obtain ⟨n, c', hw⟩ := hd
      refine le_iSup_of_le n (le_iInf₂ fun m hm => ?_)
      rw [simB_done_mono O ξ S c0 ω n c' hw m hm]
      simp only [hhdef]
      exact iSup_le fun T => by exact_mod_cast F3 n c' ω hw T
    · push Not at hd
      calc (⨆ t, (proj (run (mkProg S out) O ω ξ c0 t) : ENNReal)) ≤ ⊤ := le_top
        _ = ⨆ n : ℕ, (n : ENNReal) := ENNReal.iSup_natCast.symm
        _ ≤ _ := by
          refine iSup_mono fun n => le_iInf₂ fun m hm => ?_
          rcases hw : ((sem O ξ S m c0).walk ω).1 with c' | c'
          · exact absurd hw (hd m c')
          · simp only [hhdef]
            exact_mod_cast hm.trans (F2 m c' ω hw)
  calc ∫⁻ ω, (⨆ t, (proj (run (mkProg S out) O ω ξ c0 t) : ENNReal)) ∂fairMeasure
      ≤ ∫⁻ ω, (⨆ n, ⨅ m ≥ n, h ((sem O ξ S m c0).walk ω).1) ∂fairMeasure := lintegral_mono hpt
    _ = ∫⁻ ω, Filter.liminf (fun n => h ((sem O ξ S n c0).walk ω).1) Filter.atTop ∂fairMeasure := by
        simp only [Filter.liminf_eq_iSup_iInf_of_nat]
    _ ≤ Filter.liminf (fun n => ∫⁻ ω, h ((sem O ξ S n c0).walk ω).1 ∂fairMeasure) Filter.atTop :=
        lintegral_liminf_le (fun n => simB_meas _ _)
    _ = ⨆ n, ⨅ m ≥ n, ∫⁻ ω, h ((sem O ξ S m c0).walk ω).1 ∂fairMeasure :=
        Filter.liminf_eq_iSup_iInf_of_nat
    _ ≤ ⨆ n, ∫⁻ ω, h ((sem O ξ S n c0).walk ω).1 ∂fairMeasure :=
        iSup_mono fun n => iInf₂_le n le_rfl
    _ = _ := by simp only [hE]

theorem top_wordWork (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (out : ℕ)
    (c0 : Config) (h0 : c0.pc = 0) (hr : c0.result = none) (hf : c0.flips = 0) :
    ∫⁻ ω, wordWork (mkProg S out) O ω ξ c0 ∂fairMeasure ≤
      ⨆ n, E O ξ S n (fun c' => ((c'.word + tailW out c' : ℕ) : ENNReal))
        (fun c' => (c'.word : ENNReal)) c0 :=
  simB_work O ξ S hS out c0 h0 hr hf Config.word (tailW out) (Or.inl ⟨rfl, rfl⟩)

theorem top_bitWork (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (hS : S.WF = true) (out : ℕ)
    (c0 : Config) (h0 : c0.pc = 0) (hr : c0.result = none) (hf : c0.flips = 0) :
    ∫⁻ ω, bitWork (mkProg S out) O ω ξ c0 ∂fairMeasure ≤
      ⨆ n, E O ξ S n (fun c' => ((c'.bit + tailB out c' : ℕ) : ENNReal))
        (fun c' => (c'.bit : ENNReal)) c0 :=
  simB_work O ξ S hS out c0 h0 hr hf Config.bit (tailB out) (Or.inr ⟨rfl, rfl⟩)

end HCLS

end


