-- Prove2me | solution 1 for StationaryBipMatching.proposal_dominance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:33:58.197731+00:00
-- url     : https://prove2.me/submissions/92297e5e-264b-471b-af35-f0cf8ba377ad

import Definitions.hex_be.hex_41.Def_SBM_DYN_LibB
import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals
import Theorems.hex_2d.hex_32.Thm_StationaryBipMatching_proposal_tail_fixed_state
import Theorems.hex_20.hex_ec.Thm_StationaryBipMatching_rule_policy_admissible
import Theorems.hex_b4.hex_c1.Thm_StationaryBipMatching_proposal_rule_measurable
import Theorems.hex_4f.hex_66.Thm_StationaryBipMatching_indep_chain_test_function

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s t T : ℝ} {π : MatchingPolicy}
def gdplus (V : State n → ℝ) (i : Fin n) (s : State n) := V (incr s i) - V s
def gdminus (V : State n → ℝ) (i : Fin n) (s : State n) := V (decr s i) - V s
def gbShock (π : MatchingPolicy) (V : State n → ℝ) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if kind D ω k = some i then gdplus V i (pop D π (arr D ω k) ω) else 0
def gdShock (π : MatchingPolicy) (V : State n → ℝ) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if Live D π i (dep D ω k) ω k then gdminus V i (pop D π (dep D ω k) ω) else 0
def gshock (D : Instance n) (π : MatchingPolicy) (V : State n → ℝ) (T : ℝ) (ω : RandomSeeds) :=
  (∑ i, tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
    (fun k ω => gdplus V i (pop D π (arr D ω k) ω)) ω)
  + ∑ i, tally D T (fun k ω => Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T)
    (fun k ω => gdminus V i (pop D π (dep D ω k) ω)) ω
lemma gpulse_change (h : Path D ω) (hf : feasiblePath D π ω) (ht : t ≤ T) (V : State n → ℝ) :
    (∑ i, pulse D ω T (arr D ω) (gbShock (D:=D) π V ω i) t) +
      (∑ i, pulse D ω T (dep D ω) (gdShock (D:=D) π V ω i) t) =
    V (preNow D π ω t) - V (pop D π t ω) := by
  rw [pre_role]
  by_cases ha : ∃ k, arr D ω k = t
  · obtain ⟨k,rfl⟩ := ha
    obtain ⟨i,hi⟩ := h.typ k
    have hb : ∀ j, pulse D ω T (arr D ω) (gbShock (D:=D) π V ω j) (arr D ω k) = gbShock (D:=D) π V ω j k :=
      fun _ => pulse_one h.strict.injective _ (h.mem_born.mpr ht)
    have hd (j) : pulse D ω T (dep D ω) (gdShock (D:=D) π V ω j) (arr D ω k) = 0 := by
      by_cases e : ∃ m, dep D ω m = arr D ω k
      · obtain ⟨m,hm⟩ := e
        have eq : m=k := by_contra fun h' => h.dep_arr _ _ h' hm
        subst m
        rw [←hm,pulse_dep h _ (hm.le.trans ht)]
        simp [gdShock,Live,hm]
      exact pulse_none _ _ _ _ e
    rw [pool_birth h hf,role_insert (pool_miss h π k)
      (i:=i) (fun j => by simp [types,hi,eq_comm])]
    simp [hb,hd,gbShock,hi,gdplus,h.pop_role]
  simp only [fun i => pulse_none D ω (gbShock (D:=D) π V ω i) T ha,Finset.sum_const_zero,zero_add]
  by_cases hd : ∃ k, dep D ω k = t
  · obtain ⟨k,rfl⟩ := hd
    obtain ⟨i,hi⟩ := h.typ k
    have hb (j) := pulse_dep h (gdShock (D:=D) π V ω j) ht
    have hk : arr D ω k < dep D ω k :=
      (dep_ge D h.pos k).lt_of_ne (fun e => ha ⟨k,e⟩)
    rw [pool_depart h π hk]
    by_cases hl : k ∈ livePool D π ω (dep D ω k)
    · have hf' := ((h.livePool _ _ _).mp hl).2.2
      rw [role_erase hl (i:=i) (fun j => by simp [types,hi,eq_comm])]
      simp [hb,gdShock,Live,hi,hk,hf',gdminus,h.pop_role]
    · have hf' : ¬Fresh π ω (dep D ω k) k := by simpa [h.livePool,hk] using hl
      simp [hb,gdShock,Live,hf',Finset.erase_eq_of_notMem hl,h.pop_role]
  have he : ¬event D ω t := not_or.mpr ⟨ha,hd⟩
  simp [fun i => pulse_none D ω (gdShock (D:=D) π V ω i) T hd,pool_none h π he,h.pop_role]
lemma gshock_eq (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (V : State n → ℝ) :
    gshock D π V T ω = ∑ t ∈ history D π ω T, (V (preNow D π ω t) - V (pop D π t ω)) := by
  have hs (t) (ht : t ∈ history D π ω T) :=
    gpulse_change h hf ((hist_mem h hf hT).mp ht).2.1 V
  refine Eq.trans ?_ (Finset.sum_congr rfl hs)
  rw [Finset.sum_add_distrib,Finset.sum_comm,
      Finset.sum_comm (s:=history D π ω T)]
  unfold gshock
  congr 1
  · apply Finset.sum_congr rfl;intro i _
    rw [pulse_sum h hf hT _ (fun k => ⟨h.birth k,.inl ⟨k,rfl⟩⟩)]
    unfold tally
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold gbShock;split_ifs <;> first | rfl | tauto
  apply Finset.sum_congr rfl;intro i _
  rw [pulse_sum h hf hT _ (fun k => ⟨(h.birth k).trans_le (dep_ge D h.pos k),.inr ⟨k,rfl⟩⟩)]
  unfold tally
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold gdShock;split_ifs <;> first | rfl | tauto
lemma gshock_balance (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (V : State n → ℝ) :
    paid D π T ω + V (postNow D π ω T) - V 0 - gshock D π V T ω =
      ∑ t ∈ history D π ω T, ((∑ e ∈ actNow D π ω t, pairReward D ω e)
        + V (postNow D π ω t) - V (preNow D π ω t)) := by
  have he := telescope h hf hT (fun S => V (role (types D ω) S))
  simp only [←post_role,← h.pop_role,show role (types D ω) ∅ = 0 by ext;simp [role]] at he
  rw [paid_split h hf hT,gshock_eq h hf hT]
  have : ∑ x ∈ history D π ω T, ((∑ e ∈ actNow D π ω x, pairReward D ω e) + V (postNow D π ω x) - V (preNow D π ω x))
      = ∑ x ∈ history D π ω T, (∑ e ∈ actNow D π ω x, pairReward D ω e) +
        ∑ x ∈ history D π ω T, (V (postNow D π ω x) - V (pop D π x ω)) -
        ∑ x ∈ history D π ω T, (V (preNow D π ω x) - V (pop D π x ω)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, he]; ring
lemma gdplus_bound (V : State n → ℝ) {C : ℝ} (hV : ∀ s, |V s| ≤ C) (i : Fin n) (s : State n) :
    |gdplus V i s| ≤ 2*C := by
  unfold gdplus; have := hV (incr s i); have := hV s
  rw [abs_le] at *; constructor <;> linarith
lemma gdminus_bound (V : State n → ℝ) {C : ℝ} (hV : ∀ s, |V s| ≤ C) (i : Fin n) (s : State n) :
    |gdminus V i s| ≤ 2*C := by
  unfold gdminus; have := hV (decr s i); have := hV s
  rw [abs_le] at *; constructor <;> linarith
lemma ggen_transfer (h : admissible D π) (V : State n → ℝ) {C : ℝ} (hV : ∀ s, |V s| ≤ C) (T : ℝ) :
    Transfer T (gshock D π V T) (fun p => gen D V (pop D π p.1 p.2)) := by
  apply Transfer.add
  · exact Transfer.sum fun i => transfer_birth T i ((pop_predict h (adapt h)).comp (gdplus V i))
      ⟨2*C,fun t ω => gdplus_bound V hV i _⟩
  apply Transfer.sum;intro i
  let Q := fun k t ω => Live D π i t ω k
  have hq (k) : Predict D false (fun t ω => if Q k t ω then (1:ℝ≥0∞) else 0) :=
    (Predict.const D false 1).live h (adapt h) i k
  refine (transfer_death (Q:=Q) T i ((pop_predict h (adapt h)).comp (gdminus V i))
    ⟨2*C,fun t ω => gdminus_bound V hV i _⟩ hq (fun _ _ _ ha => ⟨ha.1,ha.2.1,ha.2.2.1⟩)).congr
    EventuallyEq.rfl ?_
  have hn := Nat.zero_lt_of_lt i.isLt
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_ae D hn)] with p hp
  change Path D p.2 at hp
  change μ D i * (liveCount D π i p.1 p.2).toReal * _ = _
  rw [hp.live_count,hp.pop_eq,ENNReal.toReal_natCast];rfl
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω η : RandomSeeds} {t : ℝ}
def ruleAvail (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) : List (ℕ × Fin m) :=
  (List.range q).filterMap fun l =>
    match M.offlineTypeOf ω l with
    | some i =>
      if l ∉ ((ruleHistory M R ω q).image Prod.fst ∪ (ruleHistory M R ω q).image Prod.snd) ∧
          present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l then
        some (l, i) else none
    | none => none
def ruleCoins (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) : ℕ → ℝ := fun r =>
  if h : r < (ruleAvail M R ω q).length then Real.exp (-ω (((ruleAvail M R ω q)[r]'h).1, 3))
  else Real.exp (-ω (q, r - (ruleAvail M R ω q).length + 3))
lemma hist_succ (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ruleHistory M R ω (q+1) = match M.onlineTypeOf ω q with
    | none => ruleHistory M R ω q
    | some j => match R j (ruleAvail M R ω q) (ruleCoins M R ω q) with
      | some l => if l ∈ (ruleAvail M R ω q).map Prod.fst then insert (l, q) (ruleHistory M R ω q)
          else ruleHistory M R ω q
      | none => ruleHistory M R ω q := by
  rw [ruleHistory]; rfl
lemma hist_step (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ruleHistory M R ω (q+1) = ruleHistory M R ω q ∨
      ∃ l, ruleHistory M R ω (q+1) = insert (l, q) (ruleHistory M R ω q) := by
  rw [hist_succ]
  split
  · exact .inl rfl
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
lemma hist_lt (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ∀ e ∈ ruleHistory M R ω q, e.2 < q := by
  induction q with
  | zero => simp [ruleHistory]
  | succ q ih =>
    intro e he
    rcases hist_step M R ω q with h | ⟨l, h⟩
    · rw [h] at he; exact (ih e he).trans (Nat.lt_succ_self q)
    · rw [h, Finset.mem_insert] at he
      rcases he with rfl | he
      · exact Nat.lt_succ_self q
      · exact (ih e he).trans (Nat.lt_succ_self q)
lemma hist_mono (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ruleHistory M R ω q ⊆ ruleHistory M R ω (q+1) := by
  rcases hist_step M R ω q with h | ⟨l, h⟩ <;> rw [h]
  exact Finset.subset_insert _ _
lemma hist_mono' (M : Market m k) (R : Rule m k) (ω : RandomSeeds) {a b : ℕ} (hab : a ≤ b) :
    ruleHistory M R ω a ⊆ ruleHistory M R ω b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (hist_mono M R ω b)
lemma hist_iff (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) (e : ℕ × ℕ) :
    e ∈ ruleHistory M R ω q ↔ e.2 < q ∧ e ∈ ruleHistory M R ω (e.2+1) := by
  constructor
  · intro he
    refine ⟨hist_lt M R ω q e he, ?_⟩
    have hq := hist_lt M R ω q e he
    by_contra hn
    have key : ∀ r, e.2 + 1 ≤ r → e ∉ ruleHistory M R ω r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact hn
      | succ r hr ih =>
        rcases hist_step M R ω r with h | ⟨l, h⟩
        · rw [h]; exact ih
        · rw [h, Finset.mem_insert]
          rintro (rfl | h')
          · simp at hr
          · exact ih h'
    exact key q hq he
  · rintro ⟨hq, he⟩
    exact hist_mono' M R ω hq he
lemma offType_prior (M : Market m k) (h : Prior M.toInstance true t ω η) {l : ℕ}
    (hl : arr M.toInstance ω l < t) : M.offlineTypeOf ω l = M.offlineTypeOf η l := by
  have e := (h.birth l (.inl hl)).2
  unfold Market.offlineTypeOf
  rw [show arrivalType _ ω l = arrivalType _ η l from e]
lemma onType_prior (M : Market m k) (h : Prior M.toInstance true t ω η) {l : ℕ}
    (hl : arr M.toInstance ω l < t) : M.onlineTypeOf ω l = M.onlineTypeOf η l := by
  have e := (h.birth l (.inl hl)).2
  unfold Market.onlineTypeOf
  rw [show arrivalType _ ω l = arrivalType _ η l from e]
lemma present_prior (M : Market m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {l q : ℕ} (hlq : l ≤ q)
    (hq : arr M.toInstance ω q < t) :
    present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l ↔
      present M.toInstance η (arrivalTime M.toInstance.toMarkedPoissonData η q) l := by
  have hl : arr M.toInstance ω l < t := (hw.strict.monotone hlq).trans_lt hq
  have e1 := h.birth q (.inl hq)
  have e2 := h.birth l (.inl hl)
  have hd : arr M.toInstance ω q < dep M.toInstance ω l ↔
      arr M.toInstance ω q < dep M.toInstance η l := by
    by_cases e : dep M.toInstance ω l < t ∨ dep M.toInstance η l < t
    · rw [h.leave l e]
    push Not at e
    exact iff_of_true (hq.trans_le e.1) (hq.trans_le e.2)
  unfold present
  rw [← show arrivalTime _ ω q = arrivalTime _ η q from e1.1,
    ← show arrivalTime _ ω l = arrivalTime _ η l from e2.1,
    ← show arrivalType _ ω l = arrivalType _ η l from e2.2]
  unfold arr dep at hd
  simp only [hd]
lemma avail_prior (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {q : ℕ} (hq : arr M.toInstance ω q < t)
    (he : ruleHistory M R ω q = ruleHistory M R η q) :
    ruleAvail M R ω q = ruleAvail M R η q := by
  unfold ruleAvail
  rw [he]
  apply List.filterMap_congr
  intro l hl
  have hlq : l < q := List.mem_range.mp hl
  have hl' : arr M.toInstance ω l < t := (hw.strict hlq).trans hq
  rw [offType_prior M h hl', present_prior M hw h hlq.le hq]
lemma coins_prior (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {q : ℕ} (hq : arr M.toInstance ω q < t)
    (he : ruleHistory M R ω q = ruleHistory M R η q) :
    ruleCoins M R ω q = ruleCoins M R η q := by
  have ha := avail_prior M R hw h hq he
  funext r
  unfold ruleCoins
  rw [← ha]
  split
  · rename_i hr
    have hmem := List.getElem_mem hr
    unfold ruleAvail at hmem
    obtain ⟨l, hl, hl'⟩ := List.mem_filterMap.mp hmem
    have hlq : l < q := List.mem_range.mp hl
    have hfst : ((ruleAvail M R ω q)[r]'hr).1 = l := by
      unfold ruleAvail
      revert hl'
      split
      · split
        · intro hh; rw [← Option.some.inj hh]
        · intro hh; exact absurd hh (by simp)
      · intro hh; exact absurd hh (by simp)
    rw [hfst, show ω (l, 3) = η (l, 3) from h.coins l 0 (.inr ((hw.strict hlq).trans hq))]
  · rw [show ω (q, r - (ruleAvail M R ω q).length + 3) = η (q, _) from h.coins q _ (.inr hq)]
lemma hist_agree (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) {q : ℕ} (hq : arr M.toInstance ω q < t) :
    ruleHistory M R ω (q+1) = ruleHistory M R η (q+1) := by
  have hs (q : ℕ) (hq : arr M.toInstance ω q < t)
      (he : ruleHistory M R ω q = ruleHistory M R η q) :
      ruleHistory M R ω (q+1) = ruleHistory M R η (q+1) := by
    rw [hist_succ, hist_succ (ω := η), onType_prior M h hq, avail_prior M R hw h hq he,
      coins_prior M R hw h hq he, he]
  induction q with
  | zero => exact hs 0 hq rfl
  | succ q ih => exact hs _ hq (ih ((hw.strict (Nat.lt_succ_self q)).trans hq))
lemma rule_earlier (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (h : Prior M.toInstance true t ω η) (e : ℕ × ℕ)
    (hm : Earlier (rulePolicy M R) ω t e) : Earlier (rulePolicy M R) η t e := by
  unfold Earlier rulePolicy at *
  split at hm
  · rename_i he
    have hlt := (ENNReal.ofReal_lt_ofReal_iff'.mp hm).1
    have eq := hist_agree M R hw h hlt
    rw [eq] at he
    rw [if_pos he, ← show arrivalTime _ ω e.2 = arrivalTime _ η e.2 from (h.birth _ (.inl hlt)).1]
    exact hm
  · exact absurd hm (not_lt.mpr le_top)
lemma rule_adapt (M : Market m k) (R : Rule m k) (hn : 0 < m + k) :
    Adapt M.toInstance true (rulePolicy M R) :=
  ⟨{ω | Path M.toInstance ω}, path_ae M.toInstance hn, fun t _ _ hw he h e =>
    ⟨rule_earlier M R hw h e, rule_earlier M R he h.swap e⟩⟩
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω : RandomSeeds} {t : ℝ}
def off (s : State (m + k)) : Fin m → ℕ := fun i => s (Fin.castAdd k i)
def usedSet (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) : Finset ℕ :=
  (ruleHistory M R ω q).image Prod.fst ∪ (ruleHistory M R ω q).image Prod.snd
lemma offType_iff (M : Market m k) (ω : RandomSeeds) (l : ℕ) (i : Fin m) :
    M.offlineTypeOf ω l = some i ↔ kind M.toInstance ω l = some (Fin.castAdd k i) := by
  unfold Market.offlineTypeOf kind
  cases h : arrivalType M.toInstance.toMarkedPoissonData ω l with
  | none => simp
  | some a =>
    simp only
    constructor
    · intro hh
      split at hh
      · rename_i ha
        obtain rfl := Option.some.inj hh
        simp [Fin.ext_iff]
      · cases hh
    · intro hh
      obtain rfl := Option.some.inj hh
      simp
lemma onType_iff (M : Market m k) (ω : RandomSeeds) (l : ℕ) (j : Fin k) :
    M.onlineTypeOf ω l = some j ↔ kind M.toInstance ω l = some (Fin.natAdd m j) := by
  unfold Market.onlineTypeOf kind
  cases h : arrivalType M.toInstance.toMarkedPoissonData ω l with
  | none => simp
  | some a =>
    simp only
    constructor
    · intro hh
      split at hh
      · rename_i ha
        obtain rfl := Option.some.inj hh
        simp only [Option.some.injEq, Fin.ext_iff, Fin.coe_natAdd]
        omega
      · cases hh
    · intro hh
      obtain rfl := Option.some.inj hh
      simp
lemma onType_none (M : Market m k) (ω : RandomSeeds) (l : ℕ) (i : Fin m)
    (h : kind M.toInstance ω l = some (Fin.castAdd k i)) : M.onlineTypeOf ω l = none := by
  unfold Market.onlineTypeOf
  rw [show arrivalType _ ω l = _ from h]
  simp
lemma life_off (M : Market m k) (i : Fin m) :
    M.toInstance.lifetime (Fin.castAdd k i) ≠ Lifetime.immediate := by
  simp [Market.toInstance, Market.lifetimes]
lemma off_ne_on (i : Fin m) (j : Fin k) : (Fin.castAdd k i : Fin (m+k)) ≠ Fin.natAdd m j := by
  simp only [ne_eq, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd]
  omega
lemma off_normal (M : Market m k) (s : State (m + k)) : off (normal M.toInstance s) = off s := by
  funext i
  simp [off, normal, life_off M i]
lemma pol_val (M : Market m k) (R : Rule m k) (e : ℕ × ℕ) :
    rulePolicy M R e ω = if e ∈ ruleHistory M R ω (e.2+1) then
      ENNReal.ofReal (arr M.toInstance ω e.2) else ⊤ := rfl
lemma fresh_used (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) (q l : ℕ) :
    (∀ e : ℕ × ℕ, e.1 = l ∨ e.2 = l → ENNReal.ofReal (arr M.toInstance ω q) ≤ rulePolicy M R e ω) ↔
      l ∉ usedSet M R ω q := by
  simp only [usedSet, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  constructor
  · intro h
    have key (e : ℕ × ℕ) (he : e ∈ ruleHistory M R ω q) (hl : e.1 = l ∨ e.2 = l) : False := by
      have h1 := h e hl
      have hq := (hist_iff M R ω q e).mp he
      rw [pol_val, if_pos hq.2, ENNReal.ofReal_le_ofReal_iff (hw.birth _).le] at h1
      exact absurd (hw.strict.le_iff_le.mp h1) (not_le.mpr hq.1)
    exact ⟨fun e he hl => key e he (.inl hl), fun e he hl => key e he (.inr hl)⟩
  · rintro ⟨h1, h2⟩ e hl
    rw [pol_val]
    split
    · rename_i he
      rw [ENNReal.ofReal_le_ofReal_iff (hw.birth _).le]
      by_contra hc
      push Not at hc
      have hlt := hw.strict.lt_iff_lt.mp hc
      have hm : e ∈ ruleHistory M R ω q := (hist_iff M R ω q e).mpr ⟨hlt, he⟩
      rcases hl with hl | hl
      · exact h1 e hm hl
      · exact h2 e hm hl
    · exact le_top
lemma mem_avail (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q l : ℕ) (i : Fin m) :
    (l, i) ∈ ruleAvail M R ω q ↔ l < q ∧ M.offlineTypeOf ω l = some i ∧ l ∉ usedSet M R ω q ∧
      present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) l := by
  unfold ruleAvail
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hh⟩
    revert hh
    split
    · rename_i i' hi'
      split
      · rename_i hc
        intro hh
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hh)
        exact ⟨List.mem_range.mp ha, hi', hc.1, hc.2⟩
      · intro hh; cases hh
    · intro hh; cases hh
  · rintro ⟨hl, hi, hu, hp⟩
    refine ⟨l, List.mem_range.mpr hl, ?_⟩
    simp only [hi]
    exact if_pos ⟨hu, hp⟩
lemma avail_fst (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (q : ℕ) :
    ((ruleAvail M R ω q).map Prod.fst).Nodup := by
  unfold ruleAvail
  rw [List.map_filterMap]
  refine List.Nodup.filterMap ?_ List.nodup_range
  intro a a' b ha ha'
  have hh (x : ℕ) (y : ℕ) (hy : y ∈ Option.map Prod.fst (match M.offlineTypeOf ω x with
      | some i => if x ∉ usedSet M R ω q ∧
          present M.toInstance ω (arrivalTime M.toInstance.toMarkedPoissonData ω q) x then
            some (x, i) else none
      | none => none)) : y = x := by
    revert hy
    split
    · split
      · intro hy; simp at hy; exact hy.symm
      · intro hy; simp at hy
    · intro hy; simp at hy
  exact (hh a b ha).symm.trans (hh a' b ha')
lemma mem_avB (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) (l : ℕ) (i : Fin m) :
    (l ∈ availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q) ∧
      kind M.toInstance ω l = some (Fin.castAdd k i)) ↔ (l, i) ∈ ruleAvail M R ω q := by
  rw [mem_avail, availableBefore, List.mem_filter, List.mem_range, Fire.cutoff_lt hw,
    decide_eq_true_eq, offType_iff, fresh_used M R hw]
  have hq' := (onType_iff M ω q j).mp hq
  constructor
  · rintro ⟨⟨ha, hp, hf⟩, hk⟩
    have hne : l ≠ q := by
      rintro rfl
      rw [hq'] at hk
      exact off_ne_on i j (Option.some.inj hk).symm
    exact ⟨lt_of_le_of_ne (hw.strict.le_iff_le.mp ha) hne, hk, hf, hp⟩
  · rintro ⟨hl, hk, hf, hp⟩
    exact ⟨⟨(hw.strict hl).le, hp, hf⟩, hk⟩
lemma pre_off (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) (i : Fin m) :
    off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) i =
      ((ruleAvail M R ω q).map Prod.snd).count i := by
  unfold off
  rw [pre_eq]
  unfold Fire.counts
  have hs : (availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)).toFinset.filter
      (fun l => kind M.toInstance ω l = some (Fin.castAdd k i)) =
      (((ruleAvail M R ω q).filter (fun a => a.2 = i)).map Prod.fst).toFinset := by
    ext l
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, mem_avB M R hw hq l i,
      List.mem_map]
    constructor
    · intro h; exact ⟨(l, i), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
    · rintro ⟨⟨l', i'⟩, ha, rfl⟩
      have := List.mem_filter.mp ha
      simp only [decide_eq_true_eq] at this
      rw [← this.2]; exact this.1
  rw [hs, List.toFinset_card_of_nodup, List.length_map, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter]
  · congr 1
  · exact (List.Sublist.map _ List.filter_sublist).nodup (avail_fst M R ω q)
lemma pop_off (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) :
    off (pop M.toInstance (rulePolicy M R) (arr M.toInstance ω q) ω) =
      off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) := by
  funext i
  unfold off
  rw [hw.pop_role, pre_role]
  unfold role
  congr 1
  ext l
  rw [Finset.mem_filter, Finset.mem_filter, hw.livePool, hw.nowPool]
  have hq' := (onType_iff M ω q j).mp hq
  unfold types
  constructor
  · rintro ⟨⟨ha, hd, hf⟩, hk⟩
    have hne : l ≠ q := by
      rintro rfl
      rw [hq'] at hk
      exact off_ne_on i j (Option.some.inj hk).symm
    refine ⟨⟨⟨(hw.birth q).le, ha.le, _, hk, .inl (lt_of_le_of_ne hd ?_)⟩, hf⟩, hk⟩
    exact fun h => hw.dep_arr l q hne h.symm
  · rintro ⟨⟨⟨_, ha, i', hk', hd⟩, hf⟩, hk⟩
    have hne : l ≠ q := by
      rintro rfl
      rw [hq'] at hk
      exact off_ne_on i j (Option.some.inj hk).symm
    have hi' : i' = Fin.castAdd k i := Option.some.inj (hk'.symm.trans hk)
    subst hi'
    have hd' := hd.resolve_right (fun h => life_off M i h.1)
    exact ⟨⟨lt_of_le_of_ne ha (fun h => hne (hw.strict.injective h)), hd'.le, hf⟩, hk⟩
lemma pol_eq_iff (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω) (q : ℕ) (e : ℕ × ℕ) :
    rulePolicy M R e ω = ENNReal.ofReal (arr M.toInstance ω q) ↔
      e.2 = q ∧ e ∈ ruleHistory M R ω (q+1) := by
  rw [pol_val]
  split
  · rename_i he
    rw [ENNReal.ofReal_eq_ofReal_iff (hw.birth _).le (hw.birth _).le]
    constructor
    · intro h
      have := hw.strict.injective h
      exact ⟨this, this ▸ he⟩
    · rintro ⟨rfl, _⟩; rfl
  · rename_i he
    constructor
    · intro h; exact absurd h ENNReal.top_ne_ofReal
    · rintro ⟨rfl, h⟩; exact absurd h he
lemma hist_online (M : Market m k) (R : Rule m k) (ω : RandomSeeds) (e : ℕ × ℕ)
    (he : e ∈ ruleHistory M R ω (e.2+1)) : M.onlineTypeOf ω e.2 ≠ none := by
  intro hn
  rw [hist_succ, hn] at he
  exact absurd (hist_lt M R ω _ e he) (lt_irrefl _)
lemma act_empty (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) (ht : 0 ≤ t)
    (hno : ∀ q, M.onlineTypeOf ω q ≠ none → arr M.toInstance ω q ≠ t) :
    actNow M.toInstance (rulePolicy M R) ω t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  rw [act_iff hw hf ht, pol_val] at he
  split at he
  · rename_i hm
    exact hno e.2 (hist_online M R ω e hm)
      ((ENNReal.ofReal_eq_ofReal_iff (hw.birth _).le ht).mp he)
  · exact ENNReal.top_ne_ofReal he
lemma act_online (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) :
    actNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q) =
      match R j (ruleAvail M R ω q) (ruleCoins M R ω q) with
      | some l => if l ∈ (ruleAvail M R ω q).map Prod.fst then {(l, q)} else ∅
      | none => ∅ := by
  ext e
  rw [act_iff hw hf (hw.birth q).le, pol_eq_iff M R hw q e, hist_succ, hq]
  have hlt (e : ℕ × ℕ) (h : e ∈ ruleHistory M R ω q) : e.2 ≠ q := (hist_lt M R ω q e h).ne
  simp only
  rcases hR : R j (ruleAvail M R ω q) (ruleCoins M R ω q) with _ | l
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro h2 h; exact hlt e h h2
  · by_cases hl : l ∈ (ruleAvail M R ω q).map Prod.fst
    · simp only [if_pos hl, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h2, h | h⟩
        · exact h
        · exact absurd h2 (hlt e h)
      · rintro rfl; exact ⟨rfl, .inl rfl⟩
    · simp only [if_neg hl, Finset.notMem_empty, iff_false, not_and]
      intro h2 h; exact hlt e h h2
lemma post_off_none (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) (ht : 0 ≤ t)
    (ha : actNow M.toInstance (rulePolicy M R) ω t = ∅) :
    off (postNow M.toInstance (rulePolicy M R) ω t) =
      off (preNow M.toInstance (rulePolicy M R) ω t) := by
  rw [Fire.post_eq hw hf ht, off_normal, ha, pre_eq]
  congr 2
  unfold Fire.left
  exact Finset.filter_true_of_mem (fun x _ => by simp [Fire.free])
lemma post_off_one (M : Market m k) (R : Rule m k) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) {q l : ℕ} {j : Fin k} {i : Fin m}
    (hq : M.onlineTypeOf ω q = some j)
    (ha : actNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q) = {(l, q)})
    (hl : (l, i) ∈ ruleAvail M R ω q) :
    off (postNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) =
      Function.update (off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q))) i
        (off (preNow M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)) i - 1) := by
  obtain ⟨hA, hk⟩ := (mem_avB M R hw hq l i).mpr hl
  have hq' := (onType_iff M ω q j).mp hq
  rw [Fire.post_eq hw hf (hw.birth q).le, off_normal, ha, pre_eq]
  funext i'
  unfold off Fire.counts Fire.left
  rw [Finset.filter_filter]
  by_cases hii : i' = i
  · subst hii
    rw [Function.update_self]
    have : (availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)).toFinset.filter
        (fun x => Fire.free {(l, q)} x ∧ kind M.toInstance ω x = some (Fin.castAdd k i')) =
        ((availableBefore M.toInstance (rulePolicy M R) ω (arr M.toInstance ω q)).toFinset.filter
        (fun x => kind M.toInstance ω x = some (Fin.castAdd k i'))).erase l := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Fire.free, Finset.mem_singleton,
        forall_eq, ne_eq]
      constructor
      · rintro ⟨hx, ⟨h1, h2⟩, h3⟩; exact ⟨fun h => h1 h.symm, hx, h3⟩
      · rintro ⟨h1, hx, h3⟩
        refine ⟨hx, ⟨fun h => h1 h.symm, fun h => ?_⟩, h3⟩
        subst h; rw [hq'] at h3; exact off_ne_on i' j (Option.some.inj h3).symm
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hA, hk⟩)]
  · rw [Function.update_of_ne hii]
    congr 1
    ext x
    simp only [Finset.mem_filter, Fire.free, Finset.mem_singleton, forall_eq, ne_eq]
    constructor
    · rintro ⟨hx, _, h3⟩; exact ⟨hx, h3⟩
    · rintro ⟨hx, h3⟩
      refine ⟨hx, ⟨fun h => ?_, fun h => ?_⟩, h3⟩
      · subst h; rw [hk] at h3
        exact hii (Fin.castAdd_injective _ _ (Option.some.inj h3)).symm
      · subst h; rw [hq'] at h3; exact off_ne_on i' j (Option.some.inj h3).symm
lemma reward_pair (M : Market m k) {l q : ℕ} {i : Fin m} {j : Fin k}
    (hl : kind M.toInstance ω l = some (Fin.castAdd k i))
    (hq : kind M.toInstance ω q = some (Fin.natAdd m j)) :
    pairReward M.toInstance ω (l, q) = M.reward i j := by
  unfold pairReward
  rw [show arrivalType _ ω l = _ from hl, show arrivalType _ ω q = _ from hq]
  simp [Market.toInstance, Market.pairRewardFn]
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds}
def setBlock (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) : RandomSeeds :=
  fun s => if s.1 = q ∧ 3 ≤ s.2 then u (s.2 - 3) else ω s
def blockLaw : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => unitLaw)
instance block_prob : IsProbabilityMeasure blockLaw := by unfold blockLaw; infer_instance
instance uniform_prob' : IsProbabilityMeasure uniformLaw := by
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := ⟨by simp⟩
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => (volume : Measure ℝ).restrict (Icc 0 1)))
  infer_instance
def coinsOf (q : ℕ) (ω : RandomSeeds) : ℕ → ℝ := fun l => Real.exp (-ω (q, l+3))
lemma measurable_setBlock (q : ℕ) :
    Measurable (fun p : RandomSeeds × (ℕ → ℝ) => setBlock q p.1 p.2) := by
  refine measurable_pi_iff.mpr fun s => ?_
  unfold setBlock
  by_cases h : s.1 = q ∧ 3 ≤ s.2
  · simp only [h, and_self, if_true]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [h, if_false]
    exact (measurable_pi_apply _).comp measurable_fst
lemma pres_setBlock (q : ℕ) :
    MeasurePreserving (fun p : RandomSeeds × (ℕ → ℝ) => setBlock q p.1 p.2)
      (seedLaw.prod blockLaw) seedLaw := by
  refine ⟨measurable_setBlock q, Measure.eq_infinitePi (fun _ : Seed => unitLaw) ?_⟩
  intro s t h
  rw [Measure.map_apply (measurable_setBlock q) (MeasurableSet.pi s.countable_toSet fun j _ => h j)]
  let blk : Seed → Prop := fun i => i.1 = q ∧ 3 ≤ i.2
  let sA := s.filter (fun i => ¬ blk i)
  let sB := (s.filter blk).image (fun i => i.2 - 3)
  let t' : ℕ → Set ℝ := fun c => t (q, c + 3)
  have he : (fun p : RandomSeeds × (ℕ → ℝ) => setBlock q p.1 p.2) ⁻¹' (s : Set Seed).pi t =
      ((sA : Set Seed).pi t) ×ˢ ((sB : Set ℕ).pi t') := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, sA, sB, t',
      Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hp
      refine ⟨fun i ⟨hi, hb⟩ => ?_, fun c ⟨i, ⟨hi, hb⟩, hc⟩ => ?_⟩
      · have := hp i hi; simpa [setBlock, blk, hb] using this
      · have := hp i hi
        obtain ⟨i1, i2⟩ := i
        simp only [blk] at hb
        obtain ⟨rfl, hb2⟩ := hb
        subst hc
        have e : i2 - 3 + 3 = i2 := by omega
        simp only [setBlock, true_and, hb2, if_true] at this
        rw [e]; exact this
    · rintro ⟨hA, hB⟩ i hi
      by_cases hb : blk i
      · have := hB (i.2 - 3) ⟨i, ⟨hi, hb⟩, rfl⟩
        obtain ⟨i1, i2⟩ := i
        simp only [blk] at hb
        obtain ⟨rfl, hb2⟩ := hb
        have e : i2 - 3 + 3 = i2 := by omega
        simp only [setBlock, true_and, hb2, if_true]
        rw [e] at this; exact this
      · have := hA i ⟨hi, hb⟩
        simp only [setBlock]
        rw [if_neg hb]; exact this
  have hM (u : Finset Seed) : seedLaw ((u : Set Seed).pi t) = ∏ j ∈ u, unitLaw (t j) :=
    Measure.infinitePi_pi (fun _ : Seed => unitLaw) (fun j _ => h j)
  have hB : blockLaw ((sB : Set ℕ).pi t') = ∏ c ∈ sB, unitLaw (t' c) :=
    Measure.infinitePi_pi (fun _ : ℕ => unitLaw) (fun c _ => h _)
  rw [he, Measure.prod_prod, hM, hB]
  have hinj : Set.InjOn (fun i : Seed => i.2 - 3) (s.filter blk : Set Seed) := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb e
    simp only [Finset.coe_filter, Set.mem_setOf_eq, blk] at ha hb
    simp only at e
    ext
    · simp only; rw [ha.2.1, hb.2.1]
    · simp only; omega
  rw [Finset.prod_image hinj, ← Finset.prod_filter_not_mul_prod_filter s blk]
  congr 1
  apply Finset.prod_congr rfl
  rintro ⟨a1, a2⟩ ha
  simp only [Finset.mem_filter, blk] at ha
  obtain ⟨_, rfl, h2⟩ := ha
  simp only [t']
  rw [show a2 - 3 + 3 = a2 by omega]
lemma refresh_block (q : ℕ) {g : RandomSeeds → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g ω ∂seedLaw) = ∫⁻ ω, ∫⁻ u, g (setBlock q ω u) ∂blockLaw ∂seedLaw := by
  rw [← (pres_setBlock q).lintegral_comp hg]
  exact lintegral_prod _ (hg.comp (measurable_setBlock q)).aemeasurable
lemma refreshed_block (q : ℕ) {P : RandomSeeds → Prop} (h : ∀ᵐ ω ∂seedLaw, P ω) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂blockLaw, P (setBlock q ω u) :=
  Measure.ae_ae_of_ae_prod ((pres_setBlock q).quasiMeasurePreserving.ae h)
lemma arr_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) (k : ℕ) :
    arr D (setBlock q ω u) k = arr D ω k := by
  apply Finset.sum_congr rfl
  intro j _
  simp [setBlock]
lemma kind_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) (k : ℕ) :
    kind D (setBlock q ω u) k = kind D ω k := by
  simp [kind, arrivalType, setBlock]
lemma dep_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) (k : ℕ) :
    dep D (setBlock q ω u) k = dep D ω k := by
  unfold dep departureTime
  rw [show arrivalTime _ _ _ = _ from arr_block D q ω u k,
    show arrivalType _ _ _ = _ from kind_block D q ω u k]
  simp [setBlock]
lemma coins_block (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) :
    coinsOf q (setBlock q ω u) = fun l => Real.exp (-u l) := by
  funext l; simp [coinsOf, setBlock]
lemma prior_block (D : Instance n) (q : ℕ) (ω : RandomSeeds) (u : ℕ → ℝ) {t : ℝ}
    (ht : t ≤ arr D ω q) : Prior D true t (setBlock q ω u) ω := by
  refine ⟨fun k _ => ⟨arr_block D q ω u k, kind_block D q ω u k⟩, fun k _ => dep_block D q ω u k,
    fun k l hk => ?_⟩
  have hkq : k ≠ q := by
    rintro rfl
    rcases hk with hk | hk
    · simp at hk
    · rw [arr_block] at hk; exact absurd ht (not_le.mpr hk)
  simp [setBlock, hkq]
lemma unit_ac : unitLaw ≪ (volume : Measure ℝ) := by
  unfold unitLaw expMeasure gammaMeasure
  exact withDensity_absolutelyContinuous _ _
lemma unit_lt (u : ℝ) : unitLaw {x | Real.exp (-x) < u} = ENNReal.ofReal (max 0 (min u 1)) := by
  rcases le_or_gt u 0 with hu | hu
  · have : {x : ℝ | Real.exp (-x) < u} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hu.trans (Real.exp_pos _).le
    rw [this, measure_empty, max_eq_left ((min_le_left _ _).trans hu), ENNReal.ofReal_zero]
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [min_eq_left hu1, max_eq_right hu.le]
    conv_rhs => rw [← coin hu.le hu1]
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [min_eq_right hu1.le, max_eq_right zero_le_one, ENNReal.ofReal_one]
    refine le_antisymm prob_le_one ?_
    have h1 := coin (u := 1) zero_le_one le_rfl
    have h1' : unitLaw {x : ℝ | Real.exp (-x) < 1} = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
    rw [← h1']
    exact measure_mono fun x (hx : Real.exp (-x) < 1) => show Real.exp (-x) < u from hx.trans hu1
lemma unit_le (a : ℝ) : unitLaw {x | Real.exp (-x) ≤ a} = unitLaw {x | Real.exp (-x) < a} := by
  refine le_antisymm ?_ (measure_mono fun x (hx : Real.exp (-x) < a) => show Real.exp (-x) ≤ a from hx.le)
  have hs : {x : ℝ | Real.exp (-x) ≤ a} ⊆ {x | Real.exp (-x) < a} ∪ {-Real.log a} := by
    intro x hx
    rcases (show Real.exp (-x) ≤ a from hx).lt_or_eq with h | h
    · exact .inl h
    · right; simp only [Set.mem_singleton_iff]; rw [← h, Real.log_exp, neg_neg]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [unit_ac (Real.volume_singleton (a := -Real.log a)), add_zero]
lemma unit_map : unitLaw.map (fun x => Real.exp (-x)) = (volume : Measure ℝ).restrict (Icc 0 1) := by
  have hm : Measurable (fun x : ℝ => Real.exp (-x)) := by fun_prop
  haveI : IsFiniteMeasure (unitLaw.map (fun x => Real.exp (-x))) := inferInstance
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply' measurableSet_Icc]
  have e1 : (fun x : ℝ => Real.exp (-x)) ⁻¹' Iic a = {x | Real.exp (-x) ≤ a} := rfl
  have e2 : Iic a ∩ Icc (0:ℝ) 1 = Icc 0 (min a 1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
  rw [e1, unit_le, unit_lt, e2, Real.volume_Icc, sub_zero]
  rcases le_total 0 (min a 1) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
lemma block_map : blockLaw.map (fun u l => Real.exp (-u l)) = uniformLaw := by
  unfold blockLaw uniformLaw
  refine (Measure.infinitePi_map_pi (fun _ : ℕ => unitLaw) (f := fun _ (x:ℝ) => Real.exp (-x)) (fun _ => by fun_prop)).trans ?_
  congr 1
  funext _
  exact unit_map
lemma lint_coins {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ u, Φ (fun l => Real.exp (-u l)) ∂blockLaw) = ∫⁻ v, Φ v ∂uniformLaw := by
  rw [← block_map, lintegral_map hΦ (by fun_prop)]
lemma coin_factor {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {F : ℝ → RandomSeeds → α} (hF : Predict D true F) (Φ : α → (ℕ → ℝ) → ℝ≥0∞)
    (hΦ : ∀ a, Measurable (Φ a)) (i : Fin n) (q : ℕ) :
    (∫⁻ ω, (if kind D ω q = some i then Φ (F (arr D ω q) ω) (coinsOf q ω) else 0) ∂seedLaw) =
      ∫⁻ ω, (if kind D ω q = some i then ∫⁻ v, Φ (F (arr D ω q) ω) v ∂uniformLaw else 0) ∂seedLaw := by
  have mΦ : Measurable (fun p : α × (ℕ → ℝ) => Φ p.1 p.2) :=
    measurable_from_prod_countable_right (fun a => hΦ a)
  have mF : Measurable (fun ω => F (arr D ω q) ω) := hF.meas.comp ((arr_meas D q).prodMk measurable_id)
  have mc : Measurable (coinsOf q) := by
    refine measurable_pi_iff.mpr fun l => ?_
    unfold coinsOf; fun_prop
  have mk : MeasurableSet {ω | kind D ω q = some i} := measurableSet_eq_fun (kind_meas D q) measurable_const
  have mg : Measurable (fun ω => if kind D ω q = some i then Φ (F (arr D ω q) ω) (coinsOf q ω) else 0) :=
    Measurable.ite mk (mΦ.comp (mF.prodMk mc)) measurable_const
  rw [refresh_block q mg]
  obtain ⟨S, hS, hinv⟩ := hF.inv
  apply lintegral_congr_ae
  filter_upwards [hS, refreshed_block q hS] with ω hω hb
  have e : ∀ᵐ u ∂blockLaw, (if kind D (setBlock q ω u) q = some i then
      Φ (F (arr D (setBlock q ω u) q) (setBlock q ω u)) (coinsOf q (setBlock q ω u)) else 0) =
      (if kind D ω q = some i then Φ (F (arr D ω q) ω) (fun l => Real.exp (-u l)) else 0) := by
    filter_upwards [hb] with u hu
    rw [kind_block, arr_block, coins_block,
      hinv _ _ _ hu hω (prior_block D q ω u (le_refl _))]
  rw [lintegral_congr_ae e]
  by_cases hk : kind D ω q = some i
  · simp only [hk, if_true]
    exact lint_coins (hΦ _)
  · simp [hk]
lemma transfer_coin (T : ℝ) (i : Fin n) {F : ℝ → RandomSeeds → State n} (hF : Predict D true F)
    (Ψ : State n → (ℕ → ℝ) → ℝ) (hΨ : ∀ s, Measurable (Ψ s)) (R : ℝ) (hR : ∀ s u, |Ψ s u| ≤ R) :
    Transfer T (tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
      (fun k ω => Ψ (F (arr D ω k) ω) (coinsOf k ω)))
      (fun p => D.arrivalRate i * ∫ v, Ψ (F p.1 p.2) v ∂uniformLaw) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have mΨ : Measurable (fun p : State n × (ℕ → ℝ) => Ψ p.1 p.2) :=
    measurable_from_prod_countable_right (fun a => hΨ a)
  have mc (k : ℕ) : Measurable (coinsOf k) := by
    refine measurable_pi_iff.mpr fun l => ?_
    unfold coinsOf; fun_prop
  have mF (k : ℕ) : Measurable (fun ω => F (arr D ω k) ω) :=
    hF.meas.comp ((arr_meas D k).prodMk measurable_id)
  have hint (x : State n) : Integrable (Ψ x) uniformLaw :=
    Integrable.of_bound (hΨ x).aestronglyMeasurable R (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact hR x u)
  let φ (s : Bool) (x : State n) : ℝ≥0∞ := ∫⁻ v, signed s (Ψ x v) ∂uniformLaw
  have hφ (s : Bool) : Predict D true (fun t ω => φ s (F t ω)) := by
    refine ⟨(Measurable.of_discrete (f := φ s)).comp hF.meas, ?_⟩
    obtain ⟨S, hS, h⟩ := hF.inv
    exact ⟨S, hS, fun t ω η hw he hp => by simp only [h t ω η hw he hp]⟩
  let G (t : ℝ) (ω : RandomSeeds) : Bool × State n := (if t ≤ T then true else false, F t ω)
  have hG : Predict D true G := by
    refine ⟨?_, ?_⟩
    · exact (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
        measurable_const).prodMk hF.meas
    obtain ⟨S, hS, h⟩ := hF.inv
    exact ⟨S, hS, fun t ω η hw he hp => by simp only [G, h t ω η hw he hp]⟩
  refine transfer_signed hn D T _ (fun k => by measurability) (fun _ _ _ hp => hp.2) _
    (fun k => mΨ.comp ((mF k).prodMk (mc k))) ⟨R, fun k ω => hR _ _⟩
    (fun s p => ENNReal.ofReal (D.arrivalRate i) * φ s (F p.1 p.2))
    (fun s => measurable_const.mul (hφ s).meas) ?_ ?_
  · intro s
    let Φ (b : Bool × State n) (u : ℕ → ℝ) : ℝ≥0∞ := if b.1 then signed s (Ψ b.2 u) else 0
    have hΦ (b : Bool × State n) : Measurable (Φ b) := by
      unfold Φ; split
      · cases s
        · exact (hΨ _).neg.ennreal_ofReal
        · exact (hΨ _).ennreal_ofReal
      · exact measurable_const
    have e1 (k : ℕ) (ω : RandomSeeds) :
        (if kind D ω k = some i ∧ arr D ω k ≤ T then signed s (Ψ (F (arr D ω k) ω) (coinsOf k ω)) else 0) =
          (if kind D ω k = some i then Φ (G (arr D ω k) ω) (coinsOf k ω) else 0) := by
      by_cases h1 : kind D ω k = some i <;> by_cases h2 : arr D ω k ≤ T <;> simp [Φ, G, h1, h2]
    have e2 (k : ℕ) (ω : RandomSeeds) :
        (if kind D ω k = some i then ∫⁻ v, Φ (G (arr D ω k) ω) v ∂uniformLaw else 0) =
          (if kind D ω k = some i ∧ arr D ω k ≤ T then φ s (F (arr D ω k) ω) else 0) := by
      by_cases h1 : kind D ω k = some i <;> by_cases h2 : arr D ω k ≤ T <;> simp [Φ, G, h1, h2, φ]
    have mk (k : ℕ) : MeasurableSet {ω | kind D ω k = some i} :=
      measurableSet_eq_fun (kind_meas D k) measurable_const
    have mterm (k : ℕ) : Measurable (fun ω => if kind D ω k = some i then
        Φ (G (arr D ω k) ω) (coinsOf k ω) else 0) :=
      Measurable.ite (mk k) ((measurable_from_prod_countable_right
        (f := fun p : (Bool × State n) × (ℕ → ℝ) => Φ p.1 p.2) (fun b => hΦ b)).comp
        ((hG.meas.comp ((arr_meas D k).prodMk measurable_id)).prodMk (mc k))) measurable_const
    simp only [e1]
    rw [lintegral_tsum (fun k => (mterm k).aemeasurable)]
    simp only [coin_factor hG Φ hΦ i, e2]
    have mterm2 (k : ℕ) : Measurable (fun ω => if kind D ω k = some i ∧ arr D ω k ≤ T then
        φ s (F (arr D ω k) ω) else 0) :=
      Measurable.ite ((mk k).inter (measurableSet_le (arr_meas D k) measurable_const))
        ((hφ s).meas.comp ((arr_meas D k).prodMk measurable_id)) measurable_const
    rw [← lintegral_tsum (fun k => (mterm2 k).aemeasurable),
      span_birth hn (hφ s) T i]
    exact (lintegral_const_mul _ ((hφ s).meas)).symm
  · filter_upwards with p
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.positive i).le, ← mul_sub]
    congr 1
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint _)]
    simp [φ, signed]
end
end DynCore
end
end

section
open StationaryBipMatching MeasureTheory ProbabilityTheory
open Set
open scoped ENNReal Classical
set_option linter.all false
namespace DynPiv
abbrev Coin := Set.Icc (0:ℝ) 1
noncomputable abbrev U : Measure ℝ := volume.restrict (Icc 0 1)
instance coinProbability : IsProbabilityMeasure U := ⟨by simp [U]⟩
instance streamProbability : IsProbabilityMeasure uniformLaw := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => U))
  infer_instance
lemma U_univ : U.real univ = 1 := by simp [measureReal_def]
inductive CoinTree
  | leaf (hit : Bool)
  | test (p : ℝ) (yes no : CoinTree)
  | skip (next : CoinTree)
def event : CoinTree → ℕ → Set (ℕ → ℝ)
  | .leaf b, _ => if b then univ else ∅
  | .skip T, n => event T (n+1)
  | .test p A B, n => ({u | u n < p} ∩ event A (n+1)) ∪
      ({u | ¬u n < p} ∩ event B (n+1))
noncomputable def prob : CoinTree → ℝ
  | .leaf b => if b then 1 else 0
  | .skip T => prob T
  | .test p A B => U.real (Iio p) * prob A + (1-U.real (Iio p))*prob B
lemma event_meas (T : CoinTree) (n : ℕ) : MeasurableSet (event T n) := by
  induction T generalizing n with
  | leaf b => cases b <;> simp [event]
  | skip _ h => exact h _
  | test p A B ha hb =>
    have h : MeasurableSet {u : ℕ → ℝ | u n < p} := measurableSet_lt (measurable_pi_apply n) measurable_const
    exact (h.inter (ha _)).union (h.compl.inter (hb _))
def cyl (n : ℕ) (s : ℕ → Set ℝ) : Set (ℕ → ℝ) := Set.pi (Finset.range n) s
lemma extend_cyl (n : ℕ) (s : ℕ → Set ℝ) (t : Set ℝ) :
    cyl (n+1) (Function.update s n t) = cyl n s ∩ {u | u n ∈ t} := by
  ext u
  simp only [cyl,Set.mem_pi,Finset.mem_coe,Finset.mem_range,mem_inter_iff,mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using h i (by omega),
      by simpa using h n (by omega)⟩
  · rintro ⟨h,ht⟩ i hi
    by_cases e : i=n
    · simpa [e] using ht
    · simpa [Function.update_of_ne e] using h i (by omega)
lemma below (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : U.real (Iio p) = p := by
  have he : Iio p ∩ Icc 0 1 = Ico 0 p := by
    ext x; simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]; constructor <;> rintro h
    · exact ⟨h.2.1,h.1⟩
    · exact ⟨h.2,h.1,h.2.le.trans hp'⟩
  simp [U,measureReal_def,Measure.restrict_apply measurableSet_Iio,he,hp]
lemma eval_tree (T : CoinTree) (n : ℕ) (s : ℕ → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    uniformLaw.real (cyl n s ∩ event T n) =
      (∏ i ∈ Finset.range n, U.real (s i)) * prob T := by
  classical
  have base (l) (t : ℕ → Set ℝ) (ht : ∀ i, MeasurableSet (t i)) :
      uniformLaw.real (cyl l t) = ∏ i ∈ Finset.range l, U.real (t i) := by
    change ((Measure.infinitePi (fun _ : ℕ => U)) (Set.pi (Finset.range l) t)).toReal = _
    rw [Measure.infinitePi_pi _ (fun i _ => ht i),ENNReal.toReal_prod]
    rfl
  induction T generalizing n s with
  | leaf b => cases b <;> simp [event,prob,base n s hs]
  | skip A ih =>
    have ha := ih (n+1) (Function.update s n univ) (fun i => by
      by_cases e : i=n <;> simp [e,Function.update_of_ne,hs])
    rw [extend_cyl] at ha
    rw [Finset.prod_range_succ,Function.update_self,U_univ,mul_one] at ha
    have eq : (∏ i ∈ Finset.range n, U.real (Function.update s n univ i)) = ∏ i ∈ Finset.range n, U.real (s i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hi))]
    rw [eq] at ha
    simpa [event,prob] using ha
  | test p A B ia ib =>
    have recStep (Q : CoinTree) (t : Set ℝ) (ht : MeasurableSet t)
        (hQ : ∀ (l : ℕ) (v : ℕ → Set ℝ), (∀ i, MeasurableSet (v i)) →
          uniformLaw.real (cyl l v ∩ event Q l) = (∏ i ∈ Finset.range l, U.real (v i)) * prob Q) :
        uniformLaw.real (cyl n s ∩ ({u | u n ∈ t} ∩ event Q (n+1))) =
          ((∏ i ∈ Finset.range n, U.real (s i)) * U.real t) * prob Q := by
      rw [← inter_assoc,← extend_cyl,hQ,Finset.prod_range_succ,Function.update_self]
      · congr 2
        exact Finset.prod_congr rfl (fun i hi => by
          rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hi))])
      · intro i
        by_cases e : i=n <;> simp [e,Function.update_of_ne,hs,ht]
    have h : MeasurableSet {u : ℕ → ℝ | u n < p} := measurableSet_lt (measurable_pi_apply n) measurable_const
    rw [event,inter_union_distrib_left,measureReal_union]
    · calc
        _ = _ := congrArg₂ (·+·) (recStep A (Iio p) measurableSet_Iio ia)
            (recStep B (Iio p)ᶜ measurableSet_Iio.compl ib)
        _ = _ := by rw [measureReal_compl measurableSet_Iio,prob,U_univ]; ring
    · exact Set.disjoint_left.mpr (fun u hu hv => hv.2.1 hu.2.1)
    · exact (MeasurableSet.pi (Finset.range n).countable_toSet (fun i _ => hs i)).inter
        (h.compl.inter (event_meas B _))
def Hit (C : Finset ℕ) (H : ℕ) : Prop := ∃ i ∈ C, i < H
noncomputable def finish (n : ℕ) (s : PSState) (u : ℕ → ℝ) : Finset ℕ :=
  match s.pivot with
  | none => s.chosen
  | some (i,a) => if u n < a then insert i s.chosen else s.chosen
noncomputable def decision (H : ℕ) : ℕ → List ℝ → PSState → CoinTree
  | _, [], s => by
    classical
    exact match s.pivot with
      | none => .leaf (decide (Hit s.chosen H))
      | some (i,a) => .test a (.leaf (decide (Hit (insert i s.chosen) H)))
                               (.leaf (decide (Hit s.chosen H)))
  | n, v::l, s =>
    let recu := decision H (n+1) l
    match s.pivot with
    | none => .skip (recu (psSettle s.chosen n v))
    | some (i,a) => if a+v ≤ 1 then
        .test (a/(a+v)) (recu (psSettle s.chosen i (a+v))) (recu (psSettle s.chosen n (a+v)))
      else .test ((1-v)/(2-a-v)) (recu (psSettle (insert i s.chosen) n (a+v-1)))
                                 (recu (psSettle (insert n s.chosen) i (a+v-1)))
lemma decision_event (H n : ℕ) (l : List ℝ) (s : PSState) (u : ℕ → ℝ) :
    u ∈ event (decision H n l s) n ↔ Hit
      (finish (n+l.length) ((l.zipIdx n).foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s) u) H := by
  classical
  induction l generalizing n s with
  | nil =>
    cases he : s.pivot with
    | none => simp [decision,finish,event,he]
    | some z =>
      rcases z with ⟨i,a⟩
      by_cases h : u n < a <;> simp [decision,finish,event,he,h] <;> grind
  | cons v l ih =>
    have hlen : n+(v::l).length = (n+1)+l.length := by simp; omega
    rw [hlen]
    cases he : s.pivot with
    | none => simpa [decision,event,List.zipIdx_cons,psStep,he] using ih (n+1) (psSettle s.chosen n v)
    | some z =>
      rcases z with ⟨i,a⟩
      by_cases h : a+v ≤ 1
      · by_cases hu : u n < a/(a+v) <;>
          simp [decision,event,psStep,he,h,hu,List.zipIdx_cons,ih] <;> grind
      · by_cases hu : u n < (1-v)/(2-a-v) <;>
          simp [decision,event,psStep,he,h,hu,List.zipIdx_cons,ih] <;> grind
noncomputable def valAt (H : ℕ) (z : Option (ℕ × ℝ)) : ℝ :=
  match z with
  | none => 0
  | some (i,a) => if i < H then a else 0
noncomputable def score (H : ℕ) (s : PSState) (rest : ℝ) : ℝ := by
  classical exact if Hit s.chosen H then 1 else min 1 (valAt H s.pivot + rest)
lemma hit_insert (C : Finset ℕ) (i H : ℕ) :
    Hit (insert i C) H ↔ i < H ∨ Hit C H := by classical simp [Hit]
lemma score_settle (C : Finset ℕ) (i H : ℕ) {a rest : ℝ} (hr : 0 ≤ rest) :
    score H (psSettle C i a) rest =
      (if Hit C H then 1 else min 1 ((if i<H then a else 0) + rest)) := by
  classical
  by_cases h : Hit C H <;> by_cases hi : i < H <;>
    by_cases h1 : a=1 <;> by_cases h0 : a=0 <;> simp [psSettle,h1,h0,score,h,hi,hit_insert,valAt,hr]
def Valid (n : ℕ) (s : PSState) := ∀ i a, s.pivot = some (i,a) → i<n ∧ 0<a ∧ a<1
lemma valid_settle (n i : ℕ) (C : Finset ℕ) {v : ℝ} (hi : i ≤ n)
    (h0 : 0 ≤ v) (h1 : v ≤ 1) : Valid (n+1) (psSettle C i v) := by
  intro k a h
  unfold psSettle at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨by omega,by grind,by grind⟩
def remaining (H n : ℕ) (l : List ℝ) : ℝ := (l.take (H-n)).sum
lemma remain_cons (H n : ℕ) (v : ℝ) (l : List ℝ) :
    remaining H n (v::l) = (if n<H then v else 0) + remaining H (n+1) l := by
  unfold remaining
  split_ifs with h
  · rw [show H-n = (H-(n+1))+1 by omega]; simp
  · simp [show H-n=0 by omega,show H-(n+1)=0 by omega]
lemma remaining_nn (H n : ℕ) (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) :
    0 ≤ remaining H n l := List.sum_nonneg (fun a ha => hl a (List.mem_of_mem_take ha))
lemma prob_step_small (H n i : ℕ) (hi : i < n) (C : Finset ℕ) (a v t : ℝ)
    (ha : 0<a) (hv : 0≤v) (h : a+v≤1) (ht : 0≤t) (hz : H≤n → t=0) :
    U.real (Iio (a/(a+v))) * score H (psSettle C i (a+v)) t +
    (1-U.real (Iio (a/(a+v)))) * score H (psSettle C n (a+v)) t =
      score H ⟨some (i,a),C⟩ ((if n<H then v else 0)+t) := by
  have hs : 0 < a+v := by linarith
  rw [below _ (div_nonneg ha.le hs.le) ((div_le_one hs).mpr (by linarith)),
    score_settle _ _ _ ht,score_settle _ _ _ ht]
  by_cases hC : Hit C H
  · simp [score,hC]
  by_cases hn : n < H
  · simp [score,hC,valAt,hn,hi.trans hn,add_assoc]
    ring
  have ht0 := hz (le_of_not_gt hn)
  subst t
  by_cases hI : i<H
  · simp [score,hC,valAt,hn,hI,min_eq_right h,min_eq_right (show a≤1 by linarith)]
    field_simp
  · simp [score,hC,valAt,hn,hI]
lemma prob_step_large (H n i : ℕ) (hi : i<n) (C : Finset ℕ) (a v t : ℝ)
    (ha : a<1) (hv : v≤1) (h : 1<a+v) (ht : 0≤t) (hz : H≤n → t=0) :
    U.real (Iio ((1-v)/(2-a-v))) * score H (psSettle (insert i C) n (a+v-1)) t +
    (1-U.real (Iio ((1-v)/(2-a-v)))) * score H (psSettle (insert n C) i (a+v-1)) t =
      score H ⟨some (i,a),C⟩ ((if n<H then v else 0)+t) := by
  have hd : 0 < 2-a-v := by linarith
  rw [below _ (div_nonneg (by linarith) hd.le) ((div_le_one hd).mpr (by linarith)),
    score_settle _ _ _ ht, score_settle _ _ _ ht]
  by_cases hC : Hit C H
  · simp [score,hC,hit_insert]
  by_cases hn : n < H
  · simp [score,hC,hit_insert,hn,hi.trans hn,valAt,min_eq_left (show 1≤a+(v+t) by linarith)]
  have ht0 := hz (le_of_not_gt hn)
  subst t
  by_cases hI : i<H
  · simp [score,hC,hit_insert,valAt,hn,hI,min_eq_right (show a+v-1≤1 by linarith),min_eq_right ha.le]
    field_simp
    <;> ring
  · simp [score,hC,hit_insert,valAt,hn,hI]
lemma decision_prob (H n : ℕ) (l : List ℝ) (s : PSState)
    (hl : ∀ v ∈ l, 0 ≤ v ∧ v ≤ 1) (hs : Valid n s) :
    prob (decision H n l s) = score H s (remaining H n l) := by
  classical
  induction l generalizing n s with
  | nil =>
    cases s with | mk z C =>
      cases z with
      | none => by_cases hc : Hit C H <;> simp [decision,prob,score,remaining,valAt,hc]
      | some z =>
        rcases z with ⟨i,a⟩
        obtain ⟨_,ha,ha'⟩ := hs i a rfl
        by_cases hc : Hit C H <;> by_cases hi : i<H <;>
          simp [decision,prob,score,remaining,valAt,hit_insert,hc,hi,below _ ha.le ha'.le,min_eq_right ha'.le]
  | cons v l ih =>
    obtain ⟨hv,hv'⟩ := hl v (by simp)
    have hl' : ∀ x ∈ l, 0≤x ∧ x≤1 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have ht := remaining_nn H (n+1) l (fun x h => (hl' x h).1)
    have hz (hn : H≤n) : remaining H (n+1) l = 0 := by simp [remaining,show H-(n+1)=0 by omega]
    rw [remain_cons]
    cases s with | mk z C =>
      cases z with
      | none =>
        simp only [decision,prob]
        rw [ih _ _ hl' (valid_settle _ _ _ le_rfl hv hv'), score_settle _ _ _ ht]
        simp [score,valAt]
      | some z =>
        rcases z with ⟨i,a⟩
        obtain ⟨hi,ha,ha'⟩ := hs i a rfl
        by_cases h : a+v≤1
        · simp only [decision,h,if_true,prob]
          rw [ih _ _ hl' (valid_settle _ _ _ hi.le (by linarith) h),
            ih _ _ hl' (valid_settle _ _ _ le_rfl (by linarith) h)]
          exact prob_step_small _ _ _ hi _ _ _ _ ha hv h ht hz
        · simp only [decision,h,if_false,prob]
          have h₀ : 0 ≤ a+v-1 := by linarith
          have h₁ : a+v-1 ≤ 1 := by linarith
          rw [ih _ _ hl' (valid_settle _ _ _ le_rfl h₀ h₁),
            ih _ _ hl' (valid_settle _ _ _ hi.le h₀ h₁)]
          exact prob_step_large _ _ _ hi _ _ _ _ ha' hv' (lt_of_not_ge h) ht hz
lemma prefix_probability (l : List ℝ) (H : ℕ) (hl : ∀ v ∈ l, 0≤v ∧ v≤1) :
    uniformLaw.real {u | Hit (pivotalSample l u) H} = min 1 (l.take H).sum := by
  let s : PSState := ⟨none,∅⟩
  have he : {u | Hit (pivotalSample l u) H} = event (decision H 0 l s) 0 := by
    ext u
    change Hit (pivotalSample l u) H ↔ _
    rw [decision_event]
    congr 1
    unfold pivotalSample finish
    simp only [Nat.zero_add]
    cases he : (l.zipIdx.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s).pivot with
    | none => simp [s] at he; simp [he,s]
    | some z => rcases z with ⟨i,a⟩; simp [s] at he; simp [he,s]
  rw [he]
  have ev := eval_tree (decision H 0 l s) 0 (fun _ => univ) (fun _ => MeasurableSet.univ)
  have hs : Valid 0 s := by simp [s,Valid]
  simpa [cyl,decision_prob H 0 l s hl hs,score,s,Hit,valAt,remaining] using ev
lemma partition_sorted {α : Type} (f : α → ℝ) (w : ℝ) (L : List α)
    (hs : L.Pairwise fun a b => f b ≤ f a) :
    ∃ A B : List α, L = A++B ∧ (∀ x ∈ A, w ≤ f x) ∧ (∀ x ∈ B, f x < w) := by
  induction L with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    by_cases he : w ≤ f a
    · obtain ⟨A,B,e,hA,hB⟩ := ih ht
      exact ⟨a::A,B,by simp [e],by simpa using And.intro he hA,hB⟩
    · refine ⟨[],a::l,rfl,by simp,?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨lt_of_not_ge he,fun x hx => (ha x hx).trans_lt (lt_of_not_ge he)⟩
lemma hit_event (l : List ℝ) (H : ℕ) :
    {u | Hit (pivotalSample l u) H} = event (decision H 0 l ⟨none, ∅⟩) 0 := by
  let s : PSState := ⟨none,∅⟩
  ext u
  change Hit (pivotalSample l u) H ↔ _
  rw [decision_event]
  congr 1
  unfold pivotalSample finish
  simp only [Nat.zero_add]
  cases he : (l.zipIdx.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s).pivot with
  | none => simp [s] at he; simp [he,s]
  | some z => rcases z with ⟨i,a⟩; simp [s] at he; simp [he,s]
lemma hit_meas (l : List ℝ) (H : ℕ) : MeasurableSet {u | Hit (pivotalSample l u) H} := by
  rw [hit_event]; exact event_meas _ _
lemma hit_mono {S : Finset ℕ} {a b : ℕ} (h : Hit S a) (hab : a ≤ b) : Hit S b := by
  obtain ⟨x, hx, hx'⟩ := h; exact ⟨x, hx, hx'.trans_le hab⟩
lemma min_prob (l : List ℝ) (hl : ∀ v ∈ l, 0 ≤ v ∧ v ≤ 1) (x : ℕ) :
    uniformLaw {u | Hit (pivotalSample l u) (x+1) ∧ ¬ Hit (pivotalSample l u) x} ≤
      ENNReal.ofReal (l.getD x 0) := by
  have hsub : {u | Hit (pivotalSample l u) x} ⊆ {u | Hit (pivotalSample l u) (x+1)} :=
    fun u hu => hit_mono hu (Nat.le_succ x)
  have he : {u | Hit (pivotalSample l u) (x+1) ∧ ¬ Hit (pivotalSample l u) x} =
      {u | Hit (pivotalSample l u) (x+1)} \ {u | Hit (pivotalSample l u) x} := rfl
  rw [he, measure_diff hsub (hit_meas l x).nullMeasurableSet (measure_ne_top _ _)]
  have h1 := prefix_probability l (x+1) hl
  have h0 := prefix_probability l x hl
  rw [measureReal_def] at h1 h0
  rw [← ENNReal.ofReal_toReal (measure_ne_top uniformLaw {u | Hit (pivotalSample l u) (x+1)}),
    ← ENNReal.ofReal_toReal (measure_ne_top uniformLaw {u | Hit (pivotalSample l u) x}), h1, h0,
    ← ENNReal.ofReal_sub _ (le_min zero_le_one (List.sum_nonneg (fun v hv =>
      (hl v (List.mem_of_mem_take hv)).1)))]
  apply ENNReal.ofReal_le_ofReal
  have hs : (l.take (x+1)).sum = (l.take x).sum + l.getD x 0 := by
    rw [List.take_succ, List.sum_append]
    congr 1
    cases h : l[x]? with
    | none => simp [List.getD_eq_getElem?_getD, h]
    | some v => simp [List.getD_eq_getElem?_getD, h]
  have hv : 0 ≤ l.getD x 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[x]? with
    | none => simp
    | some v => simpa using (hl v (List.mem_of_getElem? h)).1
  rw [hs]
  rcases le_total 1 (l.take x).sum with h | h
  · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_right hv))]; linarith
  · rw [min_eq_right h]
    have := min_le_right 1 ((l.take x).sum + l.getD x 0)
    linarith
noncomputable def pidx (l : List ℝ) (N : ℕ) (u : ℕ → ℝ) : ℕ :=
  if h : (pivotalSample l u).Nonempty then (pivotalSample l u).min' h else N
lemma pidx_iff (l : List ℝ) (N : ℕ) (u : ℕ → ℝ) (i : ℕ) :
    pidx l N u = i ↔ (Hit (pivotalSample l u) (i+1) ∧ ¬ Hit (pivotalSample l u) i) ∨
      (i = N ∧ ∀ H, ¬ Hit (pivotalSample l u) H) := by
  unfold pidx
  split
  · rename_i h
    have hm := Finset.min'_mem _ h
    have hle (x) (hx : x ∈ pivotalSample l u) := Finset.min'_le _ x hx
    constructor
    · rintro rfl
      refine .inl ⟨⟨_, hm, Nat.lt_succ_self _⟩, ?_⟩
      rintro ⟨x, hx, hx'⟩; exact absurd (hle x hx) (not_le.mpr hx')
    · rintro (⟨⟨x, hx, hx'⟩, hn⟩ | ⟨_, hn⟩)
      · refine le_antisymm ((hle x hx).trans (Nat.lt_succ_iff.mp hx')) ?_
        by_contra hc; exact hn ⟨_, hm, not_le.mp hc⟩
      · exact absurd ⟨_, hm, Nat.lt_succ_self _⟩ (hn _)
  · rename_i h
    have hn (H) : ¬ Hit (pivotalSample l u) H := fun ⟨x, hx, _⟩ => h ⟨x, hx⟩
    constructor
    · rintro rfl; exact .inr ⟨rfl, hn⟩
    · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
      · exact absurd h1 (hn _)
      · rfl
lemma pidx_meas (l : List ℝ) (N : ℕ) : Measurable (pidx l N) := by
  refine measurable_to_countable' fun i => ?_
  have he : pidx l N ⁻¹' {i} = ({u | Hit (pivotalSample l u) (i+1)} \ {u | Hit (pivotalSample l u) i}) ∪
      ({_u | i = N} ∩ ⋂ H, {u | Hit (pivotalSample l u) H}ᶜ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, pidx_iff, Set.mem_union, Set.mem_diff,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [he]
  exact ((hit_meas l _).diff (hit_meas l _)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun H => (hit_meas l H).compl))
variable {m k : ℕ}
lemma choice_eq (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (L : List (ℕ × Fin m))
    (u : ℕ → ℝ) :
    M.proposalChoice p j L u = (M.proposalOrder j L)[pidx ((M.proposalOrder j L).map fun a => p a.2 j)
      (M.proposalOrder j L).length u]? := by
  unfold Market.proposalChoice pidx
  simp only
  split
  · rfl
  · simp
lemma choice_meas (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (L : List (ℕ × Fin m))
    (P : Option (ℕ × Fin m) → Prop) : MeasurableSet {u | P (M.proposalChoice p j L u)} := by
  simp only [choice_eq]
  exact (pidx_meas _ _) (MeasurableSet.of_discrete : MeasurableSet {i : ℕ | P ((M.proposalOrder j L)[i]?)})
lemma fun_choice_meas (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (L : List (ℕ × Fin m))
    (g : Option (ℕ × Fin m) → ℝ) : Measurable (fun u => g (M.proposalChoice p j L u)) := by
  simp only [choice_eq]
  exact (Measurable.of_discrete (f := fun i : ℕ => g ((M.proposalOrder j L)[i]?))).comp (pidx_meas _ _)
lemma count_pos {β : Type} [DecidableEq β] (l : List β) (b : β) :
    ((Finset.range l.length).filter (fun x => l[x]? = some b)).card = l.count b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ← ih,
      Finset.card_filter]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, beq_iff_eq]
lemma sort_pairwise (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) :
    ((M.proposalOrder j L).map Prod.snd).Pairwise
      (fun a b => M.reward b j < M.reward a j ∨ (M.reward a j = M.reward b j ∧ a ≤ b)) := by
  rw [List.pairwise_map]
  unfold Market.proposalOrder
  apply List.Pairwise.imp _ (List.pairwise_mergeSort _ _ L)
  · intro a b h
    split at h
    · rename_i he
      split at h
      · rename_i he'; exact .inr ⟨he, le_of_eq he'⟩
      · simp only [decide_eq_true_eq] at h; exact .inr ⟨he, le_of_lt h⟩
    · simp only [decide_eq_true_eq] at h; exact .inl h
  · intro a b c
    split_ifs <;> grind [Fin.ext_iff]
  · intro a b
    split_ifs <;> grind [Fin.ext_iff]
lemma sort_types (M : Market m k) (j : Fin k) (L L' : List (ℕ × Fin m))
    (h : ∀ i, (L.map Prod.snd).count i = (L'.map Prod.snd).count i) :
    (M.proposalOrder j L).map Prod.snd = (M.proposalOrder j L').map Prod.snd := by
  refine List.Perm.eq_of_pairwise ?_ (sort_pairwise M j L) (sort_pairwise M j L') ?_
  · intro a b _ _ hab hba
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm h2 h4
  · refine (((List.mergeSort_perm _ _).map _).trans ?_).trans ((List.mergeSort_perm _ _).map _).symm
    exact List.perm_iff_count.mpr h
lemma choice_type (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (L L' : List (ℕ × Fin m))
    (h : ∀ i, (L.map Prod.snd).count i = (L'.map Prod.snd).count i) (u : ℕ → ℝ) :
    (M.proposalChoice p j L u).map Prod.snd = (M.proposalChoice p j L' u).map Prod.snd := by
  have e := sort_types M j L L' h
  have ep : (M.proposalOrder j L).map (fun a => p a.2 j) =
      (M.proposalOrder j L').map (fun a => p a.2 j) := by
    have h1 : (M.proposalOrder j L).map (fun a => p a.2 j) =
        ((M.proposalOrder j L).map Prod.snd).map (fun i => p i j) := by rw [List.map_map]; rfl
    have h2 : (M.proposalOrder j L').map (fun a => p a.2 j) =
        ((M.proposalOrder j L').map Prod.snd).map (fun i => p i j) := by rw [List.map_map]; rfl
    rw [h1, h2, e]
  unfold Market.proposalChoice
  simp only
  rw [ep]
  split
  · rw [← List.getElem?_map, ← List.getElem?_map, e]
  · rfl
lemma countList_types (q : Fin m → ℕ) (i : Fin m) :
    ((countList q).map Prod.snd).count i = q i := by
  unfold countList
  rw [List.map_map]
  have : (Prod.snd ∘ fun p : Fin m × ℕ => (p.2, p.1)) = Prod.fst := rfl
  rw [this, List.zipIdx_map_fst, List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate]
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  simp
lemma type_bound (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (j : Fin k) (L : List (ℕ × Fin m)) (i : Fin m) :
    uniformLaw {u | (M.proposalChoice p j L u).map Prod.snd = some i} ≤
      ENNReal.ofReal (p i j * ((L.map Prod.snd).count i)) := by
  let L' := M.proposalOrder j L
  let pr := L'.map fun a => p a.2 j
  let X := (Finset.range L'.length).filter (fun x => (L'.map Prod.snd)[x]? = some i)
  have hsub : {u | (M.proposalChoice p j L u).map Prod.snd = some i} ⊆
      ⋃ x ∈ X, {u | Hit (pivotalSample pr u) (x+1) ∧ ¬ Hit (pivotalSample pr u) x} := by
    intro u hu
    simp only [Set.mem_setOf_eq, choice_eq] at hu
    rw [← List.getElem?_map] at hu
    simp only [Set.mem_iUnion]
    set x := pidx pr L'.length u with hx
    have hlt : x < L'.length := by
      have := (List.getElem?_eq_some_iff.mp hu).1
      simpa using this
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hu⟩, ?_⟩
    rcases (pidx_iff pr L'.length u x).mp hx.symm with h | ⟨h, _⟩
    · exact h
    · exact absurd h hlt.ne
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hpr : ∀ v ∈ pr, 0 ≤ v ∧ v ≤ 1 := by
    intro v hv; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv; exact hp _ _
  have hx (x) (hx : x ∈ X) : pr.getD x 0 = p i j := by
    obtain ⟨_, h⟩ := Finset.mem_filter.mp hx
    rw [List.getD_eq_getElem?_getD]
    have e : pr = (L'.map Prod.snd).map (fun i => p i j) := by rw [List.map_map]; rfl
    rw [e, List.getElem?_map, h]; rfl
  refine (Finset.sum_le_sum fun x hxX => (min_prob pr hpr x).trans_eq (by rw [hx x hxX]))
    |>.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : X.card = (L.map Prod.snd).count i := by
    have := count_pos (L'.map Prod.snd) i
    rw [List.length_map] at this
    rw [this]
    exact ((List.mergeSort_perm _ _).map _).count_eq i
  rw [hc, mul_comm, ENNReal.ofReal_mul (hp i j).1, ENNReal.ofReal_natCast]
lemma reward_eq (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ) (u : ℕ → ℝ) :
    M.proposalReward p j q u = (match (M.proposalChoice p j (countList q) u) with
      | some a => M.reward a.2 j | none => 0) := rfl
lemma reward_meas (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ) :
    Measurable (M.proposalReward p j q) :=
  fun_choice_meas M p j (countList q) (fun o => match o with | some a => M.reward a.2 j | none => 0)
lemma reward_nn (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ) (u : ℕ → ℝ) :
    0 ≤ M.proposalReward p j q u := by
  rw [reward_eq]; split
  · exact M.reward_nonneg _ _
  · exact le_rfl
lemma reward_le (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ) (u : ℕ → ℝ) :
    M.proposalReward p j q u ≤ ∑ i, M.reward i j := by
  rw [reward_eq]; split
  · exact Finset.single_le_sum (fun i _ => M.reward_nonneg i j) (Finset.mem_univ _)
  · exact Finset.sum_nonneg (fun i _ => M.reward_nonneg i j)
instance uprob : IsProbabilityMeasure uniformLaw := streamProbability
lemma gain_le (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ) :
    M.proposalGain p j q ≤ ENNReal.ofReal (∑ i, M.reward i j) := by
  unfold Market.proposalGain
  refine (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (reward_le M p j q u)).trans ?_
  simp
lemma gain_mono (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (j : Fin k) : Monotone (fun q => M.proposalGain p j q) := by
  intro q q' hqq
  simp only [Market.proposalGain]
  rw [lintegral_eq_lintegral_meas_le uniformLaw (Filter.Eventually.of_forall (reward_nn M p j q))
      (reward_meas M p j q).aemeasurable,
    lintegral_eq_lintegral_meas_le uniformLaw (Filter.Eventually.of_forall (reward_nn M p j q'))
      (reward_meas M p j q').aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [StationaryBipMatching.proposal_tail_fixed_state M p hp j q t ht,
    StationaryBipMatching.proposal_tail_fixed_state M p hp j q' t ht]
  apply ENNReal.ofReal_le_ofReal
  apply min_le_min le_rfl
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hqq i) (hp i j).1
noncomputable def Hfun (M : Market m k) (p : Fin m → Fin k → ℝ) (W : (Fin m → ℕ) → ℝ) (j : Fin k)
    (Q : Fin m → ℕ) (u : ℕ → ℝ) : ℝ :=
  match (M.proposalChoice p j (countList Q) u).map Prod.snd with
  | some i => M.reward i j + (W (Function.update Q i (Q i - 1)) - W Q)
  | none => 0
lemma Hfun_meas (M : Market m k) (p : Fin m → Fin k → ℝ) (W : (Fin m → ℕ) → ℝ) (j : Fin k)
    (Q : Fin m → ℕ) : Measurable (Hfun M p W j Q) :=
  fun_choice_meas M p j (countList Q) (fun o => match o.map Prod.snd with
    | some i => M.reward i j + (W (Function.update Q i (Q i - 1)) - W Q) | none => 0)
lemma Hfun_bound (M : Market m k) (p : Fin m → Fin k → ℝ) (W : (Fin m → ℕ) → ℝ) {C : ℝ}
    (hW : ∀ q, |W q| ≤ C) (j : Fin k) (Q : Fin m → ℕ) (u : ℕ → ℝ) :
    |Hfun M p W j Q u| ≤ (∑ i, M.reward i j) + 2 * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hW Q)
  unfold Hfun
  split
  · rename_i i _
    have h1 := Finset.single_le_sum (fun i _ => M.reward_nonneg i j) (Finset.mem_univ i)
    have h2 := M.reward_nonneg i j
    have h3 := abs_le.mp (hW (Function.update Q i (Q i - 1)))
    have h4 := abs_le.mp (hW Q)
    rw [abs_le]; constructor <;> linarith
  · simp only [abs_zero]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => M.reward_nonneg i j)]
lemma Hfun_split (M : Market m k) (p : Fin m → Fin k → ℝ) (W : (Fin m → ℕ) → ℝ) (j : Fin k)
    (Q : Fin m → ℕ) (u : ℕ → ℝ) :
    Hfun M p W j Q u = M.proposalReward p j Q u + ∑ i,
      ({u | (M.proposalChoice p j (countList Q) u).map Prod.snd = some i}.indicator
        (fun _ => W (Function.update Q i (Q i - 1)) - W Q) u) := by
  unfold Hfun
  rw [reward_eq]
  cases h : M.proposalChoice p j (countList Q) u with
  | none => simp [Set.indicator, h]
  | some a =>
    simp only [Option.map_some, Set.indicator, Set.mem_setOf_eq, h, Option.some.injEq]
    rw [Finset.sum_ite_eq]
    simp
lemma Hfun_int (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (W : (Fin m → ℕ) → ℝ) (hm : Monotone W) {C : ℝ} (hW : ∀ q, |W q| ≤ C) (j : Fin k)
    (Q : Fin m → ℕ) :
    (M.proposalGain p j Q).toReal + ∑ i, p i j * Q i * (W (Function.update Q i (Q i - 1)) - W Q) ≤
      ∫ u, Hfun M p W j Q u ∂uniformLaw := by
  have hb (f : (ℕ → ℝ) → ℝ) (mf : Measurable f) (B : ℝ) (hB : ∀ u, |f u| ≤ B) :
      Integrable f uniformLaw :=
    Integrable.of_bound mf.aestronglyMeasurable B (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact hB u)
  have mr := reward_meas M p j Q
  have ir : Integrable (M.proposalReward p j Q) uniformLaw :=
    hb _ mr _ (fun u => by rw [abs_of_nonneg (reward_nn M p j Q u)]; exact reward_le M p j Q u)
  have ii (i : Fin m) : Integrable ({u | (M.proposalChoice p j (countList Q) u).map Prod.snd = some i}.indicator
      (fun _ => W (Function.update Q i (Q i - 1)) - W Q)) uniformLaw :=
    (integrable_const _).indicator (choice_meas M p j _ (fun o => o.map Prod.snd = some i))
  simp only [Hfun_split]
  rw [integral_add ir (integrable_finset_sum _ fun i _ => ii i), integral_finset_sum _ fun i _ => ii i]
  have hg : (∫ u, M.proposalReward p j Q u ∂uniformLaw) = (M.proposalGain p j Q).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (reward_nn M p j Q))
      mr.aestronglyMeasurable]
    rfl
  rw [hg]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_indicator_const _ (choice_meas M p j _ (fun o => o.map Prod.snd = some i)), smul_eq_mul]
  have hd : W (Function.update Q i (Q i - 1)) - W Q ≤ 0 := by
    have : Function.update Q i (Q i - 1) ≤ Q := by
      intro x; by_cases hx : x = i
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    linarith [hm this]
  apply mul_le_mul_of_nonpos_right _ hd
  have tb := type_bound M p hp j (countList Q) i
  rw [countList_types] at tb
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top tb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (hp i j).1 (Nat.cast_nonneg _)))
end DynPiv
end

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ} {ω : RandomSeeds}
lemma prop_coins (M : Market m k) (p : Fin m → Fin k → ℝ) (ω : RandomSeeds) (q : ℕ) :
    (fun l => ruleCoins M (M.proposalRule p) ω q ((ruleAvail M (M.proposalRule p) ω q).length + l)) =
      coinsOf q ω := by
  funext l
  unfold ruleCoins coinsOf
  rw [dif_neg (by omega)]
  simp
lemma bal_online (M : Market m k) (p : Fin m → Fin k → ℝ) (W : (Fin m → ℕ) → ℝ)
    (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M (M.proposalRule p)) ω) {q : ℕ} {j : Fin k}
    (hq : M.onlineTypeOf ω q = some j) :
    (∑ e ∈ actNow M.toInstance (rulePolicy M (M.proposalRule p)) ω (arr M.toInstance ω q),
        pairReward M.toInstance ω e)
      + W (off (postNow M.toInstance (rulePolicy M (M.proposalRule p)) ω (arr M.toInstance ω q)))
      - W (off (preNow M.toInstance (rulePolicy M (M.proposalRule p)) ω (arr M.toInstance ω q))) =
    DynPiv.Hfun M p W j (off (pop M.toInstance (rulePolicy M (M.proposalRule p))
      (arr M.toInstance ω q) ω)) (coinsOf q ω) := by
  have hpre := pop_off M (M.proposalRule p) hw hq
  rw [hpre]
  have hcount (i : Fin m) : ((ruleAvail M (M.proposalRule p) ω q).map Prod.snd).count i =
      ((countList (off (preNow M.toInstance (rulePolicy M (M.proposalRule p)) ω
        (arr M.toInstance ω q)))).map Prod.snd).count i := by
    rw [DynPiv.countList_types, pre_off M (M.proposalRule p) hw hq]
  have hct := DynPiv.choice_type M p j _ _ hcount (coinsOf q ω)
  have hR : M.proposalRule p j (ruleAvail M (M.proposalRule p) ω q)
      (ruleCoins M (M.proposalRule p) ω q) =
      (M.proposalChoice p j (ruleAvail M (M.proposalRule p) ω q) (coinsOf q ω)).map Prod.fst := by
    show (M.proposalChoice p j _ (fun l => ruleCoins M (M.proposalRule p) ω q
      ((ruleAvail M (M.proposalRule p) ω q).length + l))).map Prod.fst = _
    rw [prop_coins]
  have hact := act_online M (M.proposalRule p) hw hf hq
  rw [hR] at hact
  unfold DynPiv.Hfun
  rw [← hct]
  rcases hc : M.proposalChoice p j (ruleAvail M (M.proposalRule p) ω q) (coinsOf q ω) with _ | ⟨l, i⟩
  · rw [hc] at hact
    simp only [Option.map_none] at hact
    rw [hact, post_off_none M _ hw hf (hw.birth q).le hact]
    simp
  · rw [hc] at hact
    have hmem : (l, i) ∈ ruleAvail M (M.proposalRule p) ω q := by
      have := DynPiv.choice_eq M p j (ruleAvail M (M.proposalRule p) ω q) (coinsOf q ω)
      rw [hc] at this
      have h1 := List.mem_of_getElem? this.symm
      unfold Market.proposalOrder at h1
      exact (List.mergeSort_perm _ _).mem_iff.mp h1
    have hl : l ∈ (ruleAvail M (M.proposalRule p) ω q).map Prod.fst :=
      List.mem_map.mpr ⟨(l, i), hmem, rfl⟩
    simp only [Option.map_some, if_pos hl] at hact
    rw [hact, post_off_one M _ hw hf hq hact hmem, Finset.sum_singleton]
    obtain ⟨_, hk⟩ := (mem_avB M (M.proposalRule p) hw hq l i).mpr hmem
    rw [reward_pair M hk ((onType_iff M ω q j).mp hq)]
    simp only [Option.map_some]
    ring
lemma bal_zero (M : Market m k) (R : Rule m k) (W : (Fin m → ℕ) → ℝ) (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M R) ω) {t : ℝ} (ht : 0 ≤ t)
    (hno : ∀ q, M.onlineTypeOf ω q ≠ none → arr M.toInstance ω q ≠ t) :
    (∑ e ∈ actNow M.toInstance (rulePolicy M R) ω t, pairReward M.toInstance ω e)
      + W (off (postNow M.toInstance (rulePolicy M R) ω t))
      - W (off (preNow M.toInstance (rulePolicy M R) ω t)) = 0 := by
  have ha := act_empty M R hw hf ht hno
  rw [ha, post_off_none M R hw hf ht ha]
  simp
lemma hist_sum (M : Market m k) (p : Fin m → Fin k → ℝ) (W : (Fin m → ℕ) → ℝ)
    (hw : Path M.toInstance ω)
    (hf : feasiblePath M.toInstance (rulePolicy M (M.proposalRule p)) ω) {T : ℝ} (hT : 0 ≤ T) :
    ∑ t ∈ history M.toInstance (rulePolicy M (M.proposalRule p)) ω T,
      ((∑ e ∈ actNow M.toInstance (rulePolicy M (M.proposalRule p)) ω t, pairReward M.toInstance ω e)
        + W (off (postNow M.toInstance (rulePolicy M (M.proposalRule p)) ω t))
        - W (off (preNow M.toInstance (rulePolicy M (M.proposalRule p)) ω t))) =
    ∑ j, tally M.toInstance T
      (fun k ω => kind M.toInstance ω k = some (Fin.natAdd m j) ∧ arr M.toInstance ω k ≤ T)
      (fun k ω => DynPiv.Hfun M p W j (off (pop M.toInstance (rulePolicy M (M.proposalRule p))
        (arr M.toInstance ω k) ω)) (coinsOf k ω)) ω := by
  set D := M.toInstance
  set π := rulePolicy M (M.proposalRule p)
  let Bt (t : ℝ) := (∑ e ∈ actNow D π ω t, pairReward D ω e) + W (off (postNow D π ω t))
    - W (off (preNow D π ω t))
  let g (q : ℕ) : ℝ := match M.onlineTypeOf ω q with
    | some j => DynPiv.Hfun M p W j (off (pop D π (arr D ω q) ω)) (coinsOf q ω)
    | none => 0
  let S := (born D T ω).filter (fun q => M.onlineTypeOf ω q ≠ none)
  have hrhs : (∑ j, tally D T (fun k ω => kind D ω k = some (Fin.natAdd m j) ∧ arr D ω k ≤ T)
      (fun k ω => DynPiv.Hfun M p W j (off (pop D π (arr D ω k) ω)) (coinsOf k ω)) ω) =
      ∑ q ∈ born D T ω, g q := by
    unfold tally
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    have hle := hw.mem_born.mp hq
    simp only [g]
    cases ho : M.onlineTypeOf ω q with
    | none =>
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨hk, _⟩
      rw [(onType_iff M ω q j).mpr hk] at ho
      cases ho
    | some j0 =>
      have e (j : Fin k) : (kind D ω q = some (Fin.natAdd m j) ∧ arr D ω q ≤ T) ↔ j0 = j := by
        rw [← onType_iff M ω q j, ho]
        simp [hle]
      simp only [e]
      rw [Finset.sum_ite_eq]
      simp
  rw [hrhs]
  have hsub : S.image (arr D ω) ⊆ history D π ω T := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    unfold history
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hq).1))
  rw [← Finset.sum_subset hsub (f := Bt) ?_]
  · rw [Finset.sum_image (fun a _ b _ h => hw.strict.injective h)]
    rw [← Finset.sum_subset (Finset.filter_subset (fun q => M.onlineTypeOf ω q ≠ none) (born D T ω)) (f := g) ?_]
    · apply Finset.sum_congr rfl
      intro q hq
      have ho := (Finset.mem_filter.mp hq).2
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp ho
      simp only [Bt, g, hj]
      exact bal_online M p W hw hf hj
    · intro q _ hq
      simp only [S, Finset.mem_filter, not_and, not_not] at hq
      simp only [g]
      rw [hq (by assumption)]
  · intro t ht hnot
    have hm := (hist_mem hw hf hT).mp ht
    refine bal_zero M _ W hw hf hm.1.le ?_
    intro q hq e
    apply hnot
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hw.mem_born.mpr (e ▸ hm.2.1), hq⟩, e⟩
end
end DynCore
end
end

section
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
namespace DynCore
open DynStochMatching.Reward StationaryBipMatching
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {m k : ℕ}
lemma zeroAvg' (D : Instance 0) (π : MatchingPolicy) : averageReward D π = 0 := by
  have emp (ω : RandomSeeds) (i) : arrivalType D.toMarkedPoissonData ω i = none := by
    cases arrivalType D.toMarkedPoissonData ω i with
    | none => rfl
    | some i => exact Fin.elim0 i
  simp [averageReward, expectedReward, accumulatedRewardPart, pairReward, emp, liminf_const]
def kapD (M : Market m k) (p : Fin m → Fin k → ℝ) (i : Fin m) : ℝ :=
  M.patience i + ∑ l, M.onRate l * p i l
def fD (M : Market m k) (p : Fin m → Fin k → ℝ) (q : Fin m → ℕ) : ℝ :=
  ∑ j, M.onRate j * (M.proposalGain p j q).toReal
def piF (M : Market m k) (p : Fin m → Fin k → ℝ) : ℝ :=
  ∑' y : Fin m → ℕ, (∏ i, (poissonMeasure (M.offRate i / kapD M p i).toNNReal).real {y i}) * fD M p y
lemma kap_pos (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (i : Fin m) : 0 < kapD M p i :=
  add_pos_of_pos_of_nonneg (M.patience_pos i)
    (Finset.sum_nonneg fun l _ => mul_nonneg (M.onRate_pos l).le (hp i l).1)
lemma gain_fin (M : Market m k) (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ) :
    M.proposalGain p j q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (DynPiv.gain_le M p j q)
lemma fD_mono (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) :
    Monotone (fD M p) := by
  intro q q' h
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (gain_fin M p j q')
    (DynPiv.gain_mono M p hp j h)) (M.onRate_pos j).le
lemma fD_nn (M : Market m k) (p : Fin m → Fin k → ℝ) (q : Fin m → ℕ) : 0 ≤ fD M p q :=
  Finset.sum_nonneg fun j _ => mul_nonneg (M.onRate_pos j).le ENNReal.toReal_nonneg
lemma fD_le (M : Market m k) (p : Fin m → Fin k → ℝ) (q : Fin m → ℕ) :
    fD M p q ≤ ∑ j, M.onRate j * ∑ i, M.reward i j := by
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (M.onRate_pos j).le
  have h := DynPiv.gain_le M p j q
  have h2 : 0 ≤ ∑ i, M.reward i j := Finset.sum_nonneg fun i _ => M.reward_nonneg i j
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal h2)
lemma off_incr_c (s : State (m+k)) (i : Fin m) :
    off (incr s (Fin.castAdd k i)) = Function.update (off s) i (off s i + 1) := by
  funext i'
  unfold off incr
  by_cases h : i' = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (Fin.castAdd_injective _ _ e))]
lemma off_decr_c (s : State (m+k)) (i : Fin m) :
    off (decr s (Fin.castAdd k i)) = Function.update (off s) i (off s i - 1) := by
  funext i'
  unfold off decr
  by_cases h : i' = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (Fin.castAdd_injective _ _ e))]
lemma off_incr_n (s : State (m+k)) (j : Fin k) : off (incr s (Fin.natAdd m j)) = off s := by
  funext i'
  unfold off incr
  rw [Function.update_of_ne (off_ne_on i' j)]
lemma off_decr_n (s : State (m+k)) (j : Fin k) : off (decr s (Fin.natAdd m j)) = off s := by
  funext i'
  unfold off decr
  rw [Function.update_of_ne (off_ne_on i' j)]
lemma gen_off (M : Market m k) (W : (Fin m → ℕ) → ℝ) (s : State (m+k)) :
    gen M.toInstance (fun s => W (off s)) s = ∑ i, (M.offRate i *
      (W (Function.update (off s) i (off s i + 1)) - W (off s)) + M.patience i * (off s i : ℝ) *
      (W (Function.update (off s) i (off s i - 1)) - W (off s))) := by
  unfold gen
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [off_incr_c, off_decr_c, off_incr_n, off_decr_n, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : M.toInstance.arrivalRate (Fin.castAdd k i) = M.offRate i := by
    simp [Market.toInstance, Market.allRates]
  have h2 : finiteDeathRate (M.toInstance.lifetime (Fin.castAdd k i)) = M.patience i := by
    simp [Market.toInstance, Market.lifetimes, finiteDeathRate]
  rw [h1, h2]
  rfl
lemma rate_on (M : Market m k) (j : Fin k) : M.toInstance.arrivalRate (Fin.natAdd m j) = M.onRate j := by
  simp [Market.toInstance, Market.allRates]
lemma gen_bound (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (W : (Fin m → ℕ) → ℝ) (hm : Monotone W) {C : ℝ} (hW : ∀ q, |W q| ≤ C) (η : ℝ)
    (hG : ∀ q, (∑' y : Fin m → ℕ, (∏ i, (poissonMeasure (M.offRate i / kapD M p i).toNNReal).real {y i}) *
        fD M p y) - η - fD M p q ≤
      ∑ i, (M.offRate i * (W (Function.update q i (q i + 1)) - W q) +
        kapD M p i * (q i : ℝ) * (W (Function.update q i (q i - 1)) - W q)))
    (s : State (m+k)) :
    piF M p - η ≤ gen M.toInstance (fun s => W (off s)) s +
      ∑ j, M.toInstance.arrivalRate (Fin.natAdd m j) *
        ∫ v, DynPiv.Hfun M p W j (off s) v ∂uniformLaw := by
  set Q := off s
  have h1 := hG Q
  have h2 (j : Fin k) := DynPiv.Hfun_int M p hp W hm hW j Q
  rw [gen_off]
  simp only [rate_on]
  have h3 : ∑ j, M.onRate j * ((M.proposalGain p j Q).toReal +
      ∑ i, p i j * Q i * (W (Function.update Q i (Q i - 1)) - W Q)) ≤
      ∑ j, M.onRate j * ∫ v, DynPiv.Hfun M p W j Q v ∂uniformLaw :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 j) (M.onRate_pos j).le
  have key : ∑ j, M.onRate j * ((M.proposalGain p j Q).toReal +
      ∑ i, p i j * Q i * (W (Function.update Q i (Q i - 1)) - W Q)) =
      fD M p Q + ∑ i, (∑ l, M.onRate l * p i l) * Q i * (W (Function.update Q i (Q i - 1)) - W Q) := by
    unfold fD
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have key2 : ∑ i, (M.offRate i * (W (Function.update Q i (Q i + 1)) - W Q) +
      kapD M p i * (Q i : ℝ) * (W (Function.update Q i (Q i - 1)) - W Q)) =
      ∑ i, (M.offRate i * (W (Function.update Q i (Q i + 1)) - W Q) + M.patience i * (Q i : ℝ) *
        (W (Function.update Q i (Q i - 1)) - W Q)) +
      ∑ i, (∑ l, M.onRate l * p i l) * Q i * (W (Function.update Q i (Q i - 1)) - W Q) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold kapD
    ring
  unfold piF
  linarith
lemma pmf_sum (R : Fin m → ℝ≥0) :
    (∑' y : Fin m → ℕ, ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {y i})) = 1 := by
  have e (y : Fin m → ℕ) : ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {y i}) =
      Measure.pi (fun i => poissonMeasure (R i)) {y} := by
    rw [Measure.pi_singleton]
    simp only [measureReal_def]
    rw [← ENNReal.toReal_prod, ENNReal.ofReal_toReal]
    exact ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
  simp only [e]
  have := tsum_measure_preimage_singleton (μ := Measure.pi (fun i => poissonMeasure (R i)))
    (s := (Set.univ : Set (Fin m → ℕ))) Set.countable_univ (f := id)
    (fun y _ => MeasurableSet.of_discrete)
  simp only [Set.preimage_id, measure_univ] at this
  rw [← this]
  exact (tsum_univ (f := fun y : Fin m → ℕ => (Measure.pi fun i => poissonMeasure (R i)) {y})).symm
lemma pmf_summable (R : Fin m → ℝ≥0) :
    Summable (fun y : Fin m → ℕ => ∏ i, (poissonMeasure (R i)).real {y i}) := by
  have h := ENNReal.summable_toReal (f := fun y : Fin m → ℕ =>
    ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {y i})) (by rw [pmf_sum]; exact ENNReal.one_ne_top)
  refine h.congr fun y => ?_
  rw [ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg fun i _ => measureReal_nonneg
lemma lhs_eq (M : Market m k) (p : Fin m → Fin k → ℝ) :
    (∑ j, ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
      ENNReal.ofReal (∏ i, (poissonMeasure ((M.offRate i / (M.patience i +
        ∑ l, M.onRate l * p i l)).toNNReal)).real {q i}) * M.proposalGain p j q) =
      ENNReal.ofReal (piF M p) := by
  set w : (Fin m → ℕ) → ℝ := fun y => ∏ i, (poissonMeasure (M.offRate i / kapD M p i).toNNReal).real {y i}
  have hw (y) : 0 ≤ w y := Finset.prod_nonneg fun i _ => measureReal_nonneg
  have hs : Summable w := pmf_summable _
  have hsj (j : Fin k) : Summable (fun y => w y * (M.proposalGain p j y).toReal) := by
    refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hw y) ENNReal.toReal_nonneg)
      (fun y => mul_le_mul_of_nonneg_left ?_ (hw y)) (hs.mul_right (∑ i, M.reward i j))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (DynPiv.gain_le M p j y)).trans_eq
      (ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => M.reward_nonneg i j))
  have e1 (j : Fin k) : (∑' q : Fin m → ℕ, ENNReal.ofReal (w q) * M.proposalGain p j q) =
      ENNReal.ofReal (∑' q, w q * (M.proposalGain p j q).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hw y) ENNReal.toReal_nonneg) (hsj j)]
    apply tsum_congr
    intro y
    rw [ENNReal.ofReal_mul (hw y), ENNReal.ofReal_toReal (gain_fin M p j y)]
  change (∑ j, ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
      ENNReal.ofReal (w q) * M.proposalGain p j q) = _
  simp only [e1]
  rw [Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (M.onRate_pos j).le).symm,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (M.onRate_pos j).le
      (tsum_nonneg fun y => mul_nonneg (hw y) ENNReal.toReal_nonneg))]
  congr 1
  unfold piF fD
  have e3 (j : Fin k) : M.onRate j * ∑' y, w y * (M.proposalGain p j y).toReal =
      ∑' y, M.onRate j * (w y * (M.proposalGain p j y).toReal) := tsum_mul_left.symm
  rw [Finset.sum_congr rfl fun j _ => e3 j,
    ← Summable.tsum_finsetSum (fun j _ => (hsj j).mul_left (M.onRate j))]
  apply tsum_congr
  intro y
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [w]
  ring
lemma piF_nn (M : Market m k) (p : Fin m → Fin k → ℝ) : 0 ≤ piF M p :=
  tsum_nonneg fun y => mul_nonneg (Finset.prod_nonneg fun i _ => measureReal_nonneg) (fD_nn M p y)
theorem dyn_eta (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (hn : 0 < m + k) (η : ℝ) (hη : 0 < η) :
    ((piF M p - η : ℝ) : EReal) ≤ M.gain (rulePolicy M (M.proposalRule p)) := by
  set D := M.toInstance
  set π := rulePolicy M (M.proposalRule p)
  have hadm : admissible D π := rule_policy_admissible M _ (proposal_rule_measurable M p)
  obtain ⟨W, C, hWm, hWC, hG⟩ := indep_chain_test_function M.offRate (kapD M p) M.offRate_pos
    (kap_pos M p hp) (fD M p) (∑ j, M.onRate j * ∑ i, M.reward i j)
    (fun q => by rw [abs_of_nonneg (fD_nn M p q)]; exact fD_le M p q) (fD_mono M p hp) η hη
  let V : State (m+k) → ℝ := fun s => W (off s)
  have hV : ∀ s, |V s| ≤ C := fun s => hWC _
  have hC : 0 ≤ C := (abs_nonneg _).trans (hV 0)
  have hpred : Predict D true (pop D π) := pop_predict hadm (rule_adapt M _ hn)
  unfold Market.gain
  apply lower_avg hn hadm (c := 2 * C)
  intro T hT
  have tr := (ggen_transfer hadm V hV T).add (Transfer.sum fun j : Fin k =>
    transfer_coin T (Fin.natAdd m j) hpred (fun s u => DynPiv.Hfun M p W j (off s) u)
      (fun s => DynPiv.Hfun_meas M p W j (off s)) _ (fun s u => DynPiv.Hfun_bound M p W hWC j (off s) u))
  calc (piF M p - η) * T = ∫ _ : Point, (piF M p - η) ∂span T := (span_const _ hT.le).symm
    _ ≤ _ := integral_mono (integrable_const _) tr.rhs (fun q => gen_bound M p hp W hWm hWC η hG _)
    _ = _ := tr.eq.symm
    _ ≤ ∫ ω, (paid D π T ω + 2 * C) ∂seedLaw := by
      refine integral_mono_ae tr.lhs ((integr_paid hn hadm hT.le).add (integrable_const _)) ?_
      filter_upwards [path_ae D hn, hadm.2.2] with ω hw hf
      have hb := gshock_balance hw hf hT.le V
      have hs := hist_sum M p W hw hf hT.le
      simp only [V] at hb
      rw [hs] at hb
      have h1 := abs_le.mp (hWC (off (postNow D π ω T)))
      have h2 := abs_le.mp (hWC (off (0 : State (m+k))))
      linarith
    _ = (∫ ω, paid D π T ω ∂seedLaw) + 2 * C := by
      rw [integral_add (integr_paid hn hadm hT.le) (integrable_const _)]
      simp
theorem dyn_main (M : Market m k) (p : Fin m → Fin k → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) :
    let R := fun i => (M.offRate i / (M.patience i + ∑ l, M.onRate l * p i l)).toNNReal
    (∑ j, ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
      ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {q i}) * M.proposalGain p j q).toEReal ≤
      M.gain (rulePolicy M (M.proposalRule p)) := by
  intro R
  rcases Nat.eq_zero_or_pos (m + k) with hn | hn
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := ⟨by omega, by omega⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, EReal.coe_ennreal_zero]
    unfold Market.gain
    rw [zeroAvg' M.toInstance]
  · rw [lhs_eq M p, EReal.coe_ennreal_ofReal, max_eq_left (piF_nn M p)]
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    induction c using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hc (not_lt.mpr le_top)
    | coe x =>
      have hx : x < piF M p := EReal.coe_lt_coe_iff.mp hc
      have := dyn_eta M p hp hn (piF M p - x) (by linarith)
      rwa [sub_sub_cancel] at this
end
end DynCore
end
end

open MeasureTheory ProbabilityTheory StationaryBipMatching DynStochMatching.Reward
open scoped ENNReal NNReal
theorem solution {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) :
    let R := fun i => (M.offRate i / (M.patience i + ∑ l, M.onRate l * p i l)).toNNReal
    (∑ j, ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
      ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {q i}) * M.proposalGain p j q).toEReal ≤
      M.gain (rulePolicy M (M.proposalRule p)) :=
  DynCore.dyn_main M p hp
