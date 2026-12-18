-- Prove2me | solution 1 for StationaryBipMatching.rule_policy_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:57:59.327531+00:00
-- url     : https://prove2.me/submissions/818eb085-48ee-4da4-aee8-70f79cc612a2

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal

namespace StationaryBipMatching.ADMR
open DynStochMatching.Reward
set_option maxHeartbeats 700000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds}

def Good (ω : RandomSeeds) := ∀ i, 0 < ω i

lemma goodAE : ∀ᵐ ω ∂seedLaw, Good ω := by
  let : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  apply ae_all_iff.mpr
  intro i
  have h : seedLaw.map (fun ω => ω i) = expMeasure 1 :=
    Measure.infinitePi_map_eval (X:=fun _ : ℕ × ℕ => ℝ) (fun _ => expMeasure 1) _
  have h' : expMeasure 1 (Set.Iic 0) = 0 := by
    rw [expMeasure,gammaMeasure,withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  rw [←h,Measure.map_apply (measurable_pi_apply i) measurableSet_Iic] at h'
  rw [ae_iff]
  simp only [not_lt];exact h'

section
variable {m : MeasurableSpace RandomSeeds} {S : Set RandomSeeds} {α β : Type}
def Known (m : MeasurableSpace RandomSeeds) (S : Set RandomSeeds) (f : RandomSeeds → α) :=
  ∀ a, ∃ U, @MeasurableSet _ m U ∧ ∀ ω ∈ S, ω ∈ U ↔ f ω = a

lemma Known.pull {f : RandomSeeds → α} {g : RandomSeeds → β}
    [Countable α] (h : Known m S f)
    (hg : ∀ ω ∈ S, ∀ η ∈ S, f ω=f η → g ω=g η) : Known m S g := by
  intro b
  choose U hU hU' using h
  refine ⟨⋃ a : {a | ∃ ω ∈ S, f ω=a ∧ g ω=b}, U a,
    @MeasurableSet.iUnion _ _ m _ _ (fun _ => hU _),?_⟩
  intro ω hω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a,η,hη,ha,hb⟩,hw⟩
    exact (hg _ hω _ hη (((hU' _ _ hω).mp hw).trans ha.symm)).trans hb
  · intro hb
    exact ⟨⟨f ω,ω,hω,rfl,hb⟩,(hU' _ _ hω).mpr rfl⟩

lemma Known.pair {f : RandomSeeds → α} {g : RandomSeeds → β} (h : Known m S f) (hg : Known m S g) :
    Known m S (fun ω => (f ω,g ω)) := by
  rintro ⟨a,b⟩
  obtain ⟨A,hA,hA'⟩ := h a
  obtain ⟨B,hB,hB'⟩ := hg b
  refine ⟨A∩B,hA.inter hB,?_⟩
  intro ω hω;rw [Set.mem_inter_iff,hA' _ hω,hB' _ hω,Prod.mk.injEq]

lemma Known.vec {ι : Type} [Countable ι] {f : RandomSeeds → ι → α}
    (h : ∀ i, Known m S (fun ω => f ω i)) : Known m S f := by
  intro a
  choose U hU hU' using fun i => h i (a i)
  refine ⟨⋂ i, U i,@MeasurableSet.iInter _ _ m _ _ hU,?_⟩
  intro ω hω
  simp only [Set.mem_iInter,fun i => hU' i ω hω,funext_iff]

end




section Feasible
lemma presentArrival (D : Instance n) (hω : Good ω) (k : ℕ)
    (hty : arrivalType D.toMarkedPoissonData ω k ≠ none) :
    present D ω (arrivalTime D.toMarkedPoissonData ω k) k := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hty
  refine ⟨?_,le_rfl,i,hi,?_⟩
  · exact Finset.sum_nonneg fun q _ => div_nonneg (hω _).le (Finset.sum_nonneg fun j _ => (D.positive j).le)
  · unfold departureTime
    rw [hi]
    cases hl : D.lifetime i with
    | immediate => exact Or.inr ⟨rfl,rfl⟩
    | exponential r hr => dsimp only;rw [hl];exact Or.inl (lt_add_of_pos_right _ (div_pos (hω _) hr))
end Feasible

section Info
variable {m : MeasurableSpace RandomSeeds} {S : Set RandomSeeds} {α β : Type}
def Read (m : MeasurableSpace RandomSeeds) (S : Set RandomSeeds) (f : RandomSeeds → ℝ) :=
  ∃ g, Measurable[m] g ∧ ∀ ω ∈ S, g ω = f ω
lemma Known.cond {h : RandomSeeds → Prop} (hh : Known m S h)
    {f g : RandomSeeds → α} (hf : Known m S f) (hg : Known m S g) :
    Known m S (fun ω => if h ω then f ω else g ω) := by
  intro a
  obtain ⟨U,hU,hU'⟩ := hh True
  obtain ⟨P,hP,hP'⟩ := hf a
  obtain ⟨Q,hQ,hQ'⟩ := hg a
  refine ⟨_,hU.ite hP hQ,?_⟩
  intro ω hω
  simp only [Set.ite,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,hU' _ hω,eq_iff_iff,iff_true,hP' _ hω,hQ' _ hω]
  split <;> tauto
lemma Known.ofSet {p : RandomSeeds → Prop} {U : Set RandomSeeds}
    (hU : @MeasurableSet _ m U) (h : ∀ ω ∈ S, ω ∈ U ↔ p ω) : Known m S p := by
  intro a
  by_cases ha : a
  · exact ⟨_,hU,fun ω hω => by simp [ha,h _ hω]⟩
  · exact ⟨_,hU.compl,fun ω hω => by simp [ha,h _ hω]⟩
lemma Known.const (a : α) : Known m S (fun _ => a) := by
  intro b
  by_cases h : a=b
  · exact ⟨Set.univ,@MeasurableSet.univ _ m,fun _ _ => by simp [h]⟩
  · exact ⟨∅,@MeasurableSet.empty _ m,fun _ _ => by simp [h]⟩
lemma Read.lt {f g : RandomSeeds → ℝ} (hf : Read m S f) (hg : Read m S g) :
    Known m S (fun ω => f ω < g ω) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact Known.ofSet (measurableSet_lt hu hv) (fun ω hω => by simp [hu' _ hω,hv' _ hω])
lemma Read.const (a : ℝ) : Read m S (fun _ => a) := ⟨_,@measurable_const _ _ _ m a,fun _ _ => rfl⟩


lemma Known.branch {f : RandomSeeds → α} [Countable α] (h : Known m S f)
    {g : RandomSeeds → β} (h' : ∀ a : α, Known m (S ∩ {ω | f ω = a}) g) : Known m S g := by
  intro b
  choose U hU hU' using h
  choose V hV hV' using fun a => h' a b
  refine ⟨⋃ a, U a ∩ V a,@MeasurableSet.iUnion _ _ m _ _ (fun i => (hU i).inter (hV i)),?_⟩
  intro ω hω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨a,hu,hv⟩
    exact (hV' a _ ⟨hω,(hU' a _ hω).mp hu⟩).mp hv
  · intro hg
    exact ⟨f ω,(hU' _ _ hω).mpr rfl,(hV' _ _ ⟨hω,rfl⟩).mpr hg⟩

lemma Known.congr {f g : RandomSeeds → α} (hf : Known m S f)
    (h : ∀ ω ∈ S, g ω=f ω) : Known m S g := by
  intro a; obtain ⟨U,hU,hU'⟩ := hf a
  exact ⟨U,hU,fun ω hω => by rw [hU' _ hω,h _ hω]⟩

lemma Read.subset {f : RandomSeeds → ℝ} (hf : Read m S f) {T : Set RandomSeeds}
    (h : T ⊆ S) : Read m T f := by
  obtain ⟨g,hg,hg'⟩ := hf
  exact ⟨g,hg,fun ω hω => hg' _ (h hω)⟩

lemma Read.toss {f : RandomSeeds → ℝ} (hf : Read m S f) :
    Read m S (fun ω => Real.exp (-f ω)) := by
  obtain ⟨g,hg,hg'⟩ := hf
  exact ⟨_,hg.neg.exp,fun ω hω => by simp only [Pi.neg_apply]; rw [hg' _ hω]⟩

lemma Known.cat {f : RandomSeeds → ℝ} (hf : Read m S f) (r : ℕ) (p : Fin r → ℝ) :
    Known m S (fun ω => categorical r p (f ω)) := by
  unfold categorical
  induction List.finRange r with
  | nil => exact Known.const none
  | cons i is ih =>
    let q := ∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ i), p j
    apply Known.congr ((hf.lt (Read.const q)).cond (Known.const (some i)) ih)
    intro ω _
    rw [List.find?_cons]
    by_cases h : f ω < q <;> unfold q at h ⊢ <;> simp [h]
lemma Known.present (D : Instance n) (j k : ℕ)
    (ht : Known m S (fun ω => arrivalType D.toMarkedPoissonData ω j))
    (hj : Read m S (fun ω => arrivalTime D.toMarkedPoissonData ω j))
    (hk : Read m S (fun ω => arrivalTime D.toMarkedPoissonData ω k))
    (hd : Known m S (fun ω => arrivalTime D.toMarkedPoissonData ω k < departureTime D ω j)) :
    Known m S (fun ω => DynStochMatching.Reward.present D ω (arrivalTime D.toMarkedPoissonData ω k) j) := by
  apply (ht.pair ((hk.lt (Read.const 0)).pair ((hk.lt hj).pair ((hj.lt hk).pair hd)))).pull
  intro ω _ η _ hh
  simp only [Prod.mk.injEq] at hh
  unfold DynStochMatching.Reward.present
  simp only [←not_lt,le_antisymm_iff,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2]
end Info

section Raw
abbrev raw : MeasurableSpace RandomSeeds := inferInstance

lemma readArrival (D : Instance n) (k : ℕ) :
    Measurable (fun ω => arrivalTime D.toMarkedPoissonData ω k) := by
  unfold arrivalTime
  fun_prop

lemma readType (D : Instance n) (k : ℕ) :
    Known raw Set.univ (fun ω => arrivalType D.toMarkedPoissonData ω k) :=
  Known.cat (Read.toss (f:=fun ω => ω (k,1)) ⟨_,measurable_pi_apply _,fun _ _ => rfl⟩) _ _

lemma readPast (D : Instance n) (j k : ℕ) :
    Known raw Set.univ (fun ω => arrivalTime D.toMarkedPoissonData ω k < departureTime D ω j) := by
  apply (readType D j).branch
  intro a
  let f := fun ω : RandomSeeds => arrivalTime D.toMarkedPoissonData ω j +
    match a with | some i => lifetimeDuration (D.lifetime i) (ω (j,2)) | none => 0
  have hf : Measurable f := by
    unfold f
    apply Measurable.add (readArrival _ _)
    cases a with
    | none => exact measurable_const
    | some i =>
      dsimp only
      unfold lifetimeDuration
      cases D.lifetime i with
      | immediate => exact measurable_const
      | exponential r hr => exact (measurable_pi_apply _).div_const _
  apply Known.ofSet (measurableSet_lt (readArrival D k) hf)
  intro ω hω
  simp only [Set.mem_ofPred_eq,f,departureTime]
  rw [hω.2];rfl
end Raw

section Reveal
variable (D : Instance n) (t : ℝ) (k : ℕ)
def occurred : Set RandomSeeds :=
  {ω | arrivalTime D.toMarkedPoissonData ω k ≤ t}
def domain : Set RandomSeeds := {ω | Good ω} ∩ occurred D t k

lemma observed : Measurable[observableSpace D t] (observation D t) := by
  rw [measurable_iff_comap_le]
  exact le_rfl



lemma earlier {j : ℕ} (hj : j ≤ k) (hω : ω ∈ domain D t k) :
    arrivalTime D.toMarkedPoissonData ω j ≤ t := by
  apply le_trans _ hω.2
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
    (fun i _ _ => div_nonneg (hω.1 _).le (Finset.sum_nonneg fun l _ => (D.positive l).le))

lemma occurred_meas : @MeasurableSet _ (observableSpace D t) (occurred D t k) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  have h := ((observed D t).fst.eval (a:=k)).fst
  have he : occurred D t k = {ω | ((observation D t ω).1 k).1=true} := by
    ext ω
    simp only [occurred,Set.mem_ofPred_eq,observation]
    split <;> simp_all
  rw [he]
  exact h (measurableSet_singleton _)

lemma obsArrival {j : ℕ} (hj : j ≤ k) :
    Read (observableSpace D t) (domain D t k) (fun ω => arrivalTime D.toMarkedPoissonData ω j) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  refine ⟨_,((observed D t).fst.eval (a:=j)).snd.fst,?_⟩
  intro ω hω
  simp only [observation,if_pos (earlier D t k hj hω)]

lemma obsType {j : ℕ} (hj : j ≤ k) :
    Known (observableSpace D t) (domain D t k) (fun ω => arrivalType D.toMarkedPoissonData ω j) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  let code := fun a : Option (Fin n) => (a.map Fin.val).getD n
  have hinj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code] <;> omega
  intro a
  refine ⟨_,((observed D t).fst.eval (a:=j)).snd.snd (measurableSet_singleton (code a)),?_⟩
  intro ω hω
  simp only [Set.mem_preimage,Set.mem_singleton_iff,observation,if_pos (earlier D t k hj hω)]
  exact hinj.eq_iff

lemma obsPast {i : ℕ} (hi : i ≤ k) (j : ℕ) :
    Known (observableSpace D t) (domain D t k)
      (fun ω => arrivalTime D.toMarkedPoissonData ω i < departureTime D ω j) := by
  obtain ⟨f,hf,hf'⟩ := obsArrival D t k hi
  let : MeasurableSpace RandomSeeds := observableSpace D t
  have hg := (observed D t).snd.fst.eval (a:=j)
  apply Known.ofSet ((hg.fst (measurableSet_singleton false)).union (measurableSet_lt hf hg.snd))
  intro ω hω
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq,hf' _ hω,observation]
  split
  · simp
  · rename_i h
    simp [lt_of_le_of_lt (earlier D t k hi hω) (not_le.mp h)]

lemma obsCoin (j r : ℕ) :
    Read (observableSpace D t) (domain D t k) (fun ω => ω (j,r+3)) := by
  let : MeasurableSpace RandomSeeds := observableSpace D t
  exact ⟨_,(observed D t).snd.snd.eval (a:=(j,r)),fun _ _ => rfl⟩
end Reveal

section RuleHist
variable {m k : ℕ} (M : Market m k) (R : Rule m k)

/-- The available list at the arrival of `q`, given the matches `old` made so far. -/
noncomputable def avail (ω : RandomSeeds) (q : ℕ) (old : Finset (ℕ × ℕ)) : List (ℕ × Fin m) :=
  (List.range q).filterMap fun l =>
    match M.offlineTypeOf ω l with
    | some i =>
      if l ∉ (old.image Prod.fst ∪ old.image Prod.snd) ∧
          present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l then
        some (l, i) else none
    | none => none

noncomputable def coinsOf (A : List (ℕ × Fin m)) (q : ℕ) (ω : RandomSeeds) : ℕ → ℝ :=
  fun r => if h : r < A.length then Real.exp (-ω ((A[r]'h).1, 3))
    else Real.exp (-ω (q, r - A.length + 3))

noncomputable def dec (ω : RandomSeeds) (q : ℕ) (old : Finset (ℕ × ℕ)) : Option ℕ :=
  match M.onlineTypeOf ω q with
  | none => none
  | some j => R j (avail M ω q old) (coinsOf (avail M ω q old) q ω)

noncomputable def post (q : ℕ) (old : Finset (ℕ × ℕ)) (A : List (ℕ × Fin m)) (d : Option ℕ) :
    Finset (ℕ × ℕ) :=
  match d with
  | some l => if l ∈ A.map Prod.fst then insert (l, q) old else old
  | none => old

lemma hist_succ (ω : RandomSeeds) (q : ℕ) :
    ruleHistory M R ω (q + 1) =
      post q (ruleHistory M R ω q) (avail M ω q (ruleHistory M R ω q))
        (dec M R ω q (ruleHistory M R ω q)) := by
  rw [ruleHistory]
  unfold dec post
  cases M.onlineTypeOf ω q <;> rfl

lemma hist_zero (ω : RandomSeeds) : ruleHistory M R ω 0 = ∅ := rfl

lemma offType_eq {ω η : RandomSeeds} {l : ℕ}
    (h : arrivalType M.toInstance.toMarkedPoissonData ω l =
      arrivalType M.toInstance.toMarkedPoissonData η l) :
    M.offlineTypeOf ω l = M.offlineTypeOf η l := by
  unfold Market.offlineTypeOf; rw [h]

lemma onType_eq {ω η : RandomSeeds} {l : ℕ}
    (h : arrivalType M.toInstance.toMarkedPoissonData ω l =
      arrivalType M.toInstance.toMarkedPoissonData η l) :
    M.onlineTypeOf ω l = M.onlineTypeOf η l := by
  unfold Market.onlineTypeOf; rw [h]

lemma avail_agree {ω η : RandomSeeds} {q : ℕ} (old : Finset (ℕ × ℕ))
    (ht : ∀ l < q, arrivalType M.toInstance.toMarkedPoissonData ω l =
      arrivalType M.toInstance.toMarkedPoissonData η l)
    (hp : ∀ l < q, present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l =
      present M.toInstance η (arrivalTime M.toInstance.toMarkedPoissonData η q) l) :
    avail M ω q old = avail M η q old := by
  unfold avail
  apply List.filterMap_congr
  intro l hl
  have hl' := List.mem_range.mp hl
  rw [offType_eq M (ht l hl'), hp l hl']

section Known
variable {ms : MeasurableSpace RandomSeeds} {S : Set RandomSeeds}

lemma coins_meas (A : List (ℕ × Fin m)) (q : ℕ)
    (hc : ∀ a r : ℕ, Measurable[ms] (fun ω => ω (a, r + 3))) :
    Measurable[ms] (coinsOf A q) := by
  apply @measurable_pi_lambda _ _ _ ms
  intro r
  unfold coinsOf
  by_cases h : r < A.length
  · simp only [h, dite_true]
    exact (hc _ 0).neg.exp
  · simp only [h, dite_false]
    exact (hc _ _).neg.exp

lemma known_rule (hR : ∀ j L o, MeasurableSet {u : ℕ → ℝ | R j L u = o})
    (j : Fin k) (A : List (ℕ × Fin m)) (q : ℕ)
    (hc : ∀ a r : ℕ, Measurable[ms] (fun ω => ω (a, r + 3))) :
    Known ms S (fun ω => R j A (coinsOf A q ω)) := by
  intro o
  exact ⟨_, coins_meas A q hc (hR j A o), fun _ _ => Iff.rfl⟩

def onFromType (ty : Option (Fin (m + k))) : Option (Fin k) :=
  match ty with
  | some a => if h : m ≤ a.val then some ⟨a.val - m, by have := a.isLt; omega⟩ else none
  | none => none

omit [MeasurableSpace RandomSeeds] in
lemma online_eq (ω : RandomSeeds) (q : ℕ) :
    M.onlineTypeOf ω q = onFromType (arrivalType M.toInstance.toMarkedPoissonData ω q) := rfl

lemma known_hist (hR : ∀ j L o, MeasurableSet {u : ℕ → ℝ | R j L u = o}) (q : ℕ)
    (ht : ∀ j < q, Known ms S (fun ω => arrivalType M.toInstance.toMarkedPoissonData ω j))
    (hp : ∀ i < q, ∀ j < i, Known ms S (fun ω =>
      present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω i) j))
    (hc : ∀ a r : ℕ, Measurable[ms] (fun ω => ω (a, r + 3))) :
    Known ms S (fun ω => ruleHistory M R ω q) := by
  induction q with
  | zero => simpa only [hist_zero] using (Known.const (m := ms) (S := S) (∅ : Finset (ℕ × ℕ)))
  | succ q ih =>
    have hh := ih (fun j hj => ht j (by omega)) (fun i hi => hp i (by omega))
    have hv := Known.vec (m := ms) (S := S) (f := fun ω (j : Fin q) =>
      (arrivalType M.toInstance.toMarkedPoissonData ω j,
        present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) j))
      (fun j => (ht j (by omega)).pair (hp q (by omega) j j.isLt))
    have ha : Known ms S (fun ω => avail M ω q (ruleHistory M R ω q)) := by
      apply (hh.pair hv).pull
      intro ω _ η _ he
      rw [Prod.mk.injEq] at he
      have e (j : ℕ) (hj : j < q) := congrFun he.2 ⟨j, hj⟩
      simp only [Prod.mk.injEq] at e
      rw [he.1]
      exact avail_agree M _ (fun l hl => (e l hl).1) (fun l hl => (e l hl).2)
    have hd : Known ms S (fun ω => dec M R ω q (ruleHistory M R ω q)) := by
      apply ((ht q (by omega)).pair ha).branch
      rintro ⟨ty, A⟩
      cases hty : onFromType (m := m) (k := k) ty with
      | none =>
        apply Known.congr (Known.const none)
        intro ω hω
        have h2 := hω.2
        simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at h2
        unfold dec; rw [online_eq, h2.1, hty]
      | some j =>
        apply Known.congr (known_rule R hR j A q hc)
        intro ω hω
        have h2 := hω.2
        simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at h2
        unfold dec; rw [online_eq, h2.1, hty]; dsimp only; rw [h2.2]
    apply (hh.pair (ha.pair hd)).pull
    intro ω _ η _ he
    simp only [Prod.mk.injEq] at he
    rw [hist_succ, hist_succ, he.2.1, he.2.2, he.1]

end Known

section Feasible

def valid (ω : RandomSeeds) (e : ℕ × ℕ) :=
  e.1 < e.2 ∧ present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω e.2) e.1 ∧
    present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω e.2) e.2

lemma mem_avail {ω : RandomSeeds} {q l : ℕ} {old : Finset (ℕ × ℕ)}
    (h : l ∈ (avail M ω q old).map Prod.fst) :
    l < q ∧ l ∉ (old.image Prod.fst ∪ old.image Prod.snd) ∧
      present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l := by
  obtain ⟨⟨l', i⟩, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hp
  have ha' := List.mem_range.mp ha
  revert hfa
  cases M.offlineTypeOf ω a with
  | none => simp
  | some i' =>
    dsimp only
    split_ifs with hc
    · intro he; simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨ha', hc.1, hc.2⟩
    · simp

lemma dec_some {ω : RandomSeeds} {q l : ℕ} {old : Finset (ℕ × ℕ)} (h : dec M R ω q old = some l) :
    arrivalType M.toInstance.toMarkedPoissonData ω q ≠ none := by
  intro hn
  unfold dec at h
  rw [online_eq, hn] at h
  simp [onFromType] at h

lemma hist_mono (ω : RandomSeeds) : Monotone (ruleHistory M R ω) := by
  apply monotone_nat_of_le_succ
  intro q
  rw [hist_succ]
  unfold post
  split
  · split
    · exact Finset.subset_insert _ _
    · exact le_rfl
  · exact le_rfl

lemma safe (hω : Good ω) (q : ℕ) :
    (∀ e ∈ ruleHistory M R ω q, e.2 < q ∧ valid M ω e) ∧
    ∀ e ∈ ruleHistory M R ω q, ∀ f ∈ ruleHistory M R ω q, sharesAgent e f → e = f := by
  induction q with
  | zero => simp [hist_zero]
  | succ q ih =>
    rw [hist_succ]
    set old := ruleHistory M R ω q
    unfold post
    cases hdq : dec M R ω q old with
    | none => exact ⟨fun e h => ⟨Nat.lt_succ_of_lt (ih.1 _ h).1, (ih.1 _ h).2⟩, ih.2⟩
    | some i =>
      dsimp only
      split_ifs with hmem
      · obtain ⟨hi, hn, ha⟩ := mem_avail M hmem
        have hb := presentArrival M.toInstance hω q (dec_some M R hdq)
        have hsep (e) (h : e ∈ old) : i ≠ e.1 ∧ i ≠ e.2 ∧ q ≠ e.1 ∧ q ≠ e.2 := by
          have hm := (ih.1 e h).1
          have hlt := (ih.1 e h).2.1
          exact ⟨fun h' => hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, h'.symm⟩)),
            fun h' => hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, h'.symm⟩)),
            by omega, by omega⟩
        simp only [Finset.mem_insert]
        constructor
        · rintro e (rfl | h)
          · exact ⟨Nat.lt_succ_self _, hi, ha, hb⟩
          exact ⟨Nat.lt_succ_of_lt (ih.1 _ h).1, (ih.1 _ h).2⟩
        · rintro e (rfl | h) f (rfl | h') hs
          · rfl
          · simp only [sharesAgent] at hs; have := hsep _ h'; tauto
          · simp only [sharesAgent] at hs; have := hsep _ h; grind
          · exact ih.2 _ h _ h' hs
      · exact ⟨fun e h => ⟨Nat.lt_succ_of_lt (ih.1 _ h).1, (ih.1 _ h).2⟩, ih.2⟩

lemma feasible (hω : Good ω) : feasiblePath M.toInstance (rulePolicy M R) ω := by
  have h (e : ℕ × ℕ) (he : rulePolicy M R e ω ≠ ⊤) : e ∈ ruleHistory M R ω (e.2 + 1) := by
    by_contra h
    exact he (by rw [rulePolicy, if_neg h])
  constructor
  · intro e he
    have hv := ((safe M R hω _).1 _ (h e he)).2
    rw [rulePolicy, if_pos (h e he), ENNReal.toReal_ofReal hv.2.1.1]
    exact hv
  · intro e f he hf hs
    exact (safe M R hω (max (e.2 + 1) (f.2 + 1))).2 _
      (hist_mono M R ω (le_max_left _ _) (h e he)) _
      (hist_mono M R ω (le_max_right _ _) (h f hf)) hs

end Feasible

lemma measurablePolicy (hR : ∀ j L o, MeasurableSet {u : ℕ → ℝ | R j L u = o}) (e : ℕ × ℕ) :
    Measurable (rulePolicy M R e) := by
  have ha (q : ℕ) : Read raw Set.univ (fun ω => arrivalTime M.toInstance.toMarkedPoissonData ω q) :=
    ⟨_, readArrival _ _, fun _ _ => rfl⟩
  have hh := known_hist M R (ms := raw) (S := Set.univ) hR (e.2 + 1) (fun j _ => readType _ j)
    (fun i _ j _ => Known.present _ j i (readType _ j) (ha j) (ha i) (readPast _ j i))
    (fun a r => measurable_pi_apply _)
  obtain ⟨U, hU, hU'⟩ := (hh.pull (g := fun ω => e ∈ ruleHistory M R ω (e.2 + 1))
    (by intro ω _ η _ h; rw [h])) True
  have he : U = {ω | e ∈ ruleHistory M R ω (e.2 + 1)} := by
    ext ω; rw [hU' _ (Set.mem_univ _)]; simp
  rw [he] at hU
  exact Measurable.ite hU (readArrival _ e.2).ennreal_ofReal measurable_const

lemma stopped (hR : ∀ j L o, MeasurableSet {u : ℕ → ℝ | R j L u = o}) (e : ℕ × ℕ) (t : ℝ)
    (ht : 0 ≤ t) :
    ∃ A : Set RandomSeeds, @MeasurableSet RandomSeeds (observableSpace M.toInstance t) A ∧
      ∀ᵐ ω ∂seedLaw, ω ∈ A ↔ rulePolicy M R e ω ≤ ENNReal.ofReal t := by
  have hk := known_hist M R (ms := observableSpace M.toInstance t)
    (S := domain M.toInstance t e.2) hR (e.2 + 1)
    (fun j hj => obsType M.toInstance t e.2 (by omega))
    (fun i hi j hj => Known.present _ j i (obsType M.toInstance t e.2 (by omega))
      (obsArrival M.toInstance t e.2 (by omega)) (obsArrival M.toInstance t e.2 (by omega))
      (obsPast M.toInstance t e.2 (by omega) j))
    (fun a r => by
      let : MeasurableSpace RandomSeeds := observableSpace M.toInstance t
      exact (observed M.toInstance t).snd.snd.eval (a := (a, r)))
  obtain ⟨U, hU, hU'⟩ := (hk.pull
    (g := fun ω => e ∈ ruleHistory M R ω (e.2 + 1)) (by intro ω _ η _ h; rw [h])) True
  have hA := (occurred_meas M.toInstance t e.2).inter hU
  refine ⟨_, hA, ?_⟩
  filter_upwards [goodAE] with ω hω
  rw [Set.mem_inter_iff, rulePolicy]
  by_cases h : ω ∈ occurred M.toInstance t e.2
  · rw [hU' ω ⟨hω, h⟩]
    split <;> simp_all only [eq_iff_iff, iff_true, true_and, and_false,
      ENNReal.ofReal_le_ofReal_iff ht, occurred, Set.mem_ofPred_eq, ENNReal.ofReal_ne_top,
      top_le_iff]
  · have h₀ : ¬ arrivalTime M.toInstance.toMarkedPoissonData ω e.2 ≤ t := h
    split <;> simp [h, ENNReal.ofReal_le_ofReal_iff ht, h₀]

end RuleHist
end StationaryBipMatching.ADMR

open StationaryBipMatching DynStochMatching.Reward

theorem solution {m k : ℕ} (M : Market m k) (R : Rule m k)
    (hR : ∀ (j : Fin k) (L : List (ℕ × Fin m)) (o : Option ℕ), MeasurableSet {u : ℕ → ℝ | R j L u = o}) :
    admissible M.toInstance (rulePolicy M R) :=
  ⟨ADMR.measurablePolicy M R hR, fun e t ht => ADMR.stopped M R hR e t ht,
    ADMR.goodAE.mono (fun _ h => ADMR.feasible M R h)⟩
