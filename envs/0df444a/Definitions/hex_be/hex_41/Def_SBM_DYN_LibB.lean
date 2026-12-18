-- Prove2me | Definitions.hex_be.hex_41.Def_SBM_DYN_LibB
-- name    : SBM_DYN_LibB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:33:36.044364+00:00
-- url     : https://prove2.me/theorems/be41542b-2114-5da4-8227-77cd16fdc755
-- title:
--   Seed-space toolkit for stationary matching (part 2)
-- statement:
--   Seed-space toolkit for the stationary dynamic matching model of `DynStochMatching.Reward` (part 2 of 2).
--
--   For an arbitrary admissible matching policy $\pi$ on the canonical seed space, this file provides the pathwise and averaged identities behind generator (Dynkin) arguments:
--
--   1. The live-type count process $Q_\pi(t)\in\mathbb N^n$ (agents present at $t$ and not matched before $t$) is predictable, and the *transfer* identities
--   $$\mathbb E\Big[\sum_{k:\,\tau_k\le T,\ \text{type}_k=i} F(\tau_k)\Big]=\lambda_i\,\mathbb E\int_0^T F(t)\,dt,\qquad \mathbb E\Big[\sum_{k:\,d_k\le T,\ k\text{ live}} F(d_k)\Big]=\mu_i\,\mathbb E\int_0^T Q_{\pi,i}(t)F(t)\,dt$$
--   hold for bounded predictable $F$.
--   2. A telescoping decomposition of any function of the state along the event times of a path, splitting each event into an arrival/departure jump and the instantaneous matching action, and the identity of the realized reward with the sum of rewards of the actions taken.
--   3. The bound $g\le$ average reward whenever $gT\le\mathbb E[\text{reward on }[0,T]]+c$ for all $T>0$.
--
--   **Formalization Note** The code is the general part of the verified Prove2Me solution of the `DynStochMatching.Reward` mission (Apache-2.0); namespace `DynCore`. It imports part 1 (`SBM_DYN_LibA`).
-- source:
--   Aouad–Saritaç, Dynamic stochastic matching under limited time (DynStochMatching.Reward mission, verified Prove2Me solution, Apache-2.0); used for AmaniHamedani–Aouad–Pollner–Saberi arXiv:2411.08218v1, Section 2.3 (pp. 7–8)

import Definitions.hex_79.hex_1e.Def_SBM_DYN_LibA
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
variable {L : Log n} {t r : ℝ≥0∞} {k : ℕ}
def cap (t r : ℝ≥0∞) := if r ≤ t then r else ⊤
def clip (L : Log n) (t : ℝ≥0∞) : Log n :=
  ⟨fun i => cap t (L.a i),fun i => cap t (L.d i),fun i => if L.a i ≤ t then L.ty i else none⟩
lemma cap_eq (hr : r ≤ t) : cap t r = r := if_pos hr
lemma time_sub (L : Log n) (t : ℝ≥0∞) {r : ℝ≥0∞} (h : r ∈ times (clip L t)) :
    r=⊤ ∨ r ∈ times L := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp only [clip,cap]
    split
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    exact Or.inl rfl
  simp only [clip,cap]
  split
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  exact Or.inl rfl
lemma tick_ge (L : Log n) (t : ℝ≥0∞) (k : ℕ) : tick L k ≤ tick (clip L t) k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_sInf;intro r hr
    rcases time_sub L t hr.1 with e|e
    · rw [e];exact le_top
    exact tick_min e (ih.trans_lt hr.2)
lemma tick_eq (h : Path D ω) (ht : tick (raw D ω) k ≤ t) :
    tick (clip (raw D ω) t) k = tick (raw D ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply le_antisymm _ (tick_ge _ _ _)
    apply tick_min
    · have hm := (tick_mem h k).1
      generalize tick (raw D ω) (k+1)=r at hm ht ⊢
      rcases hm with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact Or.inl ⟨i,cap_eq ht⟩
      exact Or.inr ⟨i,cap_eq ht⟩
    have hl := (tick_mem h k).2
    rw [ih (hl.le.trans ht)]
    exact hl
lemma cap_le (hr : r ≤ t) (ht : t ≠ ⊤) (w : ℝ≥0∞) : cap t w ≤ r ↔ w ≤ r := by
  by_cases e : w ≤ t
  · rw [cap_eq e]
  have ne : ¬ ⊤ ≤ r := fun h => ht (top_unique (h.trans hr))
  simp only [cap,if_neg e]
  exact iff_of_false ne (fun h => e (h.trans hr))
lemma agents_eq (L : Log n) (hr : r ≤ t) (ht : t ≠ ⊤) (E : Pairs) :
    agents (clip L t) r E=agents L r E := by
  have gt (w : ℝ≥0∞) : r < cap t w ↔ r < w := by rw [←not_le,←not_le (a:=w),cap_le hr ht]
  have he (w : ℝ≥0∞) : r=cap t w ↔ r=w := by
    by_cases hw : w ≤ t
    · rw [cap_eq hw]
    rw [cap,if_neg hw]
    exact iff_of_false (fun h => ht (top_unique (h ▸ hr))) (fun h => hw (h ▸ hr))
  have hc : cutoff (clip L t) r = cutoff L r := by
    unfold cutoff
    simp only [clip,gt]
  rw [agents,agents,hc]
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  simp only [alive,clip,gt,he,cap_le hr ht]
lemma update_eq (B : Bellman D) (L : Log n) (hr : r ≤ t) (ht : t ≠ ⊤) (E : Pairs) :
    update B (clip L t) r E=update B L r E := by
  unfold update play
  rw [agents_eq L hr ht]
  have he : (agents L r E).filterMap (clip L t).ty = (agents L r E).filterMap L.ty := by
    apply List.filterMap_congr
    intro i hi
    exact if_pos ((mem_agents.mp (List.mem_toFinset.mpr hi)).2.1.1.trans hr)
  rw [he]
lemma used_eq (B : Bellman D) (h : Path D ω) (hr : tick (raw D ω) k ≤ t) (ht : t ≠ ⊤) :
    used B (clip (raw D ω) t) k=used B (raw D ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [used,used,tick_eq h hr,ih ((tick_mem h k).2.le.trans hr),update_eq B _ hr ht]
lemma exists_move (B : Bellman D) (L : Log n) (e : Edge) (ht : t ≠ ⊤) :
    time B L e ≤ t ↔ ∃ k, tick L (k+1) ≤ t ∧ e ∈ move B L k := by
  constructor
  · intro h
    have hx : ∃ k, e ∈ move B L k := by
      by_contra! hu
      exact ht (top_unique (by simpa [time,hu] using h))
    refine ⟨Nat.find hx,le_trans ?_ h,Nat.find_spec hx⟩
    apply le_iInf;intro j
    split
    · rename_i hj;exact tick_mono _ (Nat.succ_le_succ (Nat.find_min' hx hj))
    exact le_top
  rintro ⟨k,hk,he⟩
  exact iInf_le_of_le k (by rw [if_pos he];exact hk)
lemma masked (B : Bellman D) (e : Edge) (h : Path D ω) (ht : t ≠ ⊤) :
    time B (clip (raw D ω) t) e ≤ t ↔ policy B e ω ≤ t := by
  rw [policy,exists_move _ _ _ ht,exists_move _ _ _ ht]
  apply exists_congr;intro k
  by_cases he : tick (raw D ω) (k+1) ≤ t
  · simp only [move,tick_eq h he,used_eq B h ((tick_mem h k).2.le.trans he) ht,update_eq B _ he ht]
  exact iff_of_false (fun e => he ((tick_ge _ _ _).trans e.1)) (fun e => he e.1)
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
variable {B : Bellman D} {k i : ℕ} {t : ℝ} {e : Edge}
lemma cutoff_eq (h : Path D ω) (ht : 0 ≤ t) :
    cutoff (raw D ω) (ENNReal.ofReal t)=arrivalCutoff D ω t := by
  unfold cutoff arrivalCutoff
  simp only [raw,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht,arr]
lemma alive_iff (h : Path D ω) (ht : 0 ≤ t) (k : ℕ) :
    alive (raw D ω) (ENNReal.ofReal t) k ↔ present D ω t k := by
  obtain ⟨j,hj⟩ := h.typ k
  have a : 0 < dep D ω k := (h.birth k).trans_le (dep_ge _ h.pos k)
  have e : ENNReal.ofReal t=ENNReal.ofReal (arr D ω k) ↔ t=arr D ω k :=
    (ENNReal.ofReal_eq_ofReal_iff ht (h.birth _).le)
  simp only [alive,raw,ENNReal.ofReal_le_ofReal_iff ht,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht,e]
  constructor
  · rintro ⟨ha,hd⟩
    refine ⟨ht,ha,j,hj,?_⟩
    rcases hd with hd|rfl
    · exact Or.inl hd
    cases he : D.lifetime j with
    | immediate => exact Or.inr ⟨rfl,rfl⟩
    | exponential r hr =>
      left
      change arr D ω k < dep D ω k
      rw [dep_eq hj,μ,he,finiteDeathRate]
      exact lt_add_of_pos_right _ (div_pos (h.pos _) hr)
  rintro ⟨_,ha,u,hu,hd⟩
  exact ⟨ha,hd.imp_right And.right⟩
lemma tick_real (h : Path D ω) (k : ℕ) :
    ENNReal.ofReal (tick (raw D ω) (k+1)).toReal=tick (raw D ω) (k+1) :=
  ENNReal.ofReal_toReal (ext_pos h (tick_mem h k).1).2
lemma feasible (h : Path D ω) (B : Bellman D) : feasiblePath D (policy B) ω := by
  constructor
  · intro e he
    obtain ⟨k,hk⟩ := has_time he
    rw [at_time h hk]
    obtain ⟨a,b,c⟩ := (at_move h k B).1.valid e hk
    refine ⟨c,?_,?_⟩
    · rw [←alive_iff h ENNReal.toReal_nonneg,tick_real h]
      exact (mem_agents.mp a).2.1
    rw [←alive_iff h ENNReal.toReal_nonneg,tick_real h]
    exact (mem_agents.mp b).2.1
  intro e f he hf hs
  obtain ⟨k,hk⟩ := has_time he
  obtain ⟨j,hj⟩ := has_time hf
  exact (disjoint h hk hj hs).2
lemma free_before (h : Path D ω) (i k : ℕ) :
    free (used B (raw D ω) k) i ↔
    ∀ e, e.1=i ∨ e.2=i → tick (raw D ω) (k+1) ≤ policy B e ω := by
  unfold free
  simp_rw [before h]
  constructor
  · intro hy e he;exact le_of_not_gt fun hl => (not_or.mpr (hy e hl)) he
  intro hy e he;exact not_or.mp (fun hi => he.not_ge (hy e hi))
lemma available (h : Path D ω) (B : Bellman D) (ht : 0 ≤ t)
    (he : ENNReal.ofReal t=tick (raw D ω) (k+1)) :
    availableBefore D (policy B) ω t =
      agents (raw D ω) (tick (raw D ω) (k+1)) (used B (raw D ω) k) := by
  rw [availableBefore,agents,←he,cutoff_eq h ht]
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  rw [alive_iff h ht,free_before h,he]
theorem stationary_rule (B : Bellman D) (hn : 0 < n) : stationary D (policy B) := by
  constructor
  · refine ⟨rule B,?_⟩
    filter_upwards [path_ae D hn] with ω h
    intro k hk
    dsimp only
    intro e
    rw [epoch_eq h,available h B ENNReal.toReal_nonneg (tick_real h k),occurs h]
    exact plays_iff B (kind D ω) _ h.typ e
  filter_upwards [path_ae D hn] with ω h
  intro e he
  obtain ⟨k,hk⟩ := has_time he
  rw [at_time h hk]
  exact (tick_mem h k).1
lemma acted (h : Path D ω) (B : Bellman D) (ht : 0 ≤ t)
    (he : ENNReal.ofReal t=tick (raw D ω) (k+1)) : actNow D (policy B) ω t=move B (raw D ω) k := by
  ext e
  simp only [actNow,Finset.mem_filter,Finset.mem_product,Finset.mem_range,he,occurs h]
  refine and_iff_right_of_imp ?_
  intro hm
  obtain ⟨a,b,c⟩ := (at_move h k B).1.valid e hm
  rw [←cutoff_eq h ht,he]
  exact ⟨(mem_agents.mp a).1,(mem_agents.mp b).1⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
variable {t : ℝ} {i : ℕ} {π : MatchingPolicy}
lemma cutoff_lt (h : Path D ω) (t : ℝ) (i : ℕ) : i < arrivalCutoff D ω t ↔ arr D ω i ≤ t := by
  obtain ⟨k,hk⟩ := (h.grows.eventually (eventually_gt_atTop t)).exists
  have he : ∃ j, t < arr D ω j := ⟨k,hk⟩
  change i < (if g : ∃ j, t < arr D ω j then Nat.find g else 0) ↔ _
  rw [dif_pos he]
  refine ⟨fun hi => le_of_not_gt (Nat.find_min he hi),fun hi => ?_⟩
  exact h.strict.lt_iff_lt.mp (hi.trans_lt (Nat.find_spec he))
lemma matches_now (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (e : Edge) :
    e ∈ actNow D π ω t ↔ π e ω = ENNReal.ofReal t := by
  simp only [actNow,Finset.mem_filter,Finset.mem_product,Finset.mem_range,cutoff_lt h]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  obtain ⟨a,b,c⟩ := hf.1 e (he.symm ▸ ENNReal.ofReal_ne_top)
  rw [he,ENNReal.toReal_ofReal ht] at b c
  exact ⟨b.2.1,c.2.1⟩
lemma live_left (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (i : ℕ) :
    i ∈ left (availableBefore D π ω t).toFinset (actNow D π ω t) ↔
      i < arrivalCutoff D ω t ∧ present D ω t i ∧ unmatchedAt π ω i t := by
  simp only [left,Finset.mem_filter,List.mem_toFinset,availableBefore,List.mem_filter,
    List.mem_range,decide_eq_true_eq,free,matches_now h hf ht,unmatchedAt]
  constructor
  · rintro ⟨⟨hi,hp,hb⟩,hs⟩
    refine ⟨hi,hp,fun e he => Or.inr (lt_of_le_of_ne (hb e he) ?_)⟩
    exact fun h' => (not_or.mpr (hs e h'.symm)) he
  rintro ⟨hi,hp,hb⟩
  have ht' (e) (he : e.1=i ∨ e.2=i) : ENNReal.ofReal t < π e ω := by
    rcases hb _ he with h'|h'
    · rw [h'];exact ENNReal.ofReal_lt_top
    exact h'
  exact ⟨⟨hi,hp,fun e he => (ht' e he).le⟩,fun e he =>
    not_or.mp (fun h' => (ht' _ h').ne' he)⟩
lemma post_eq (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) :
    postNow D π ω t = normal D (counts (kind D ω) (left (availableBefore D π ω t).toFinset (actNow D π ω t))) := by
  ext i
  unfold postNow normal counts
  split
  · rename_i hl
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj,hk,hd,_⟩ := Finset.mem_filter.mp hj
    have ha := (cutoff_lt h t j).mp (Finset.mem_range.mp hj)
    rw [dep_eq hk,μ,hl] at hd
    simp [finiteDeathRate] at hd
    exact ha.not_gt hd
  rename_i hl
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter,Finset.mem_range,live_left h hf ht]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,⟨ht,(cutoff_lt h t k).mp a,i,b,Or.inl c⟩,d⟩,b⟩
  rintro ⟨⟨a,⟨_,_,j,hj,hd⟩,d⟩,b⟩
  have he : j=i := Option.some.inj (hj.symm.trans b)
  subst j
  exact ⟨a,b,hd.resolve_right (fun h' => hl h'.1),d⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
theorem optimal (B : Bellman D) (hn : 0 < n) : follows D (policy B) B := by
  filter_upwards [path_ae D hn] with ω h
  intro t ht
  have he : ENNReal.ofReal t ∈ times (raw D ω) := by
    rcases ht with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl ⟨j,rfl⟩
    exact Or.inr ⟨j,rfl⟩
  have h0 := (ENNReal.ofReal_pos.mp (ext_pos h he).1).le
  obtain ⟨k,hk⟩ := cover h he
  have a := available h B h0 hk.symm
  have b := acted h B h0 hk.symm
  let A := availableBefore D (policy B) ω t
  let E := actNow D (policy B) ω t
  let s := preNow D (policy B) ω t
  have hp : Play D (kind D ω) A.toFinset E (B.rule s) ∧ counts (kind D ω) A.toFinset=s := by
    unfold A E s preNow
    rw [a,b];exact at_move h k B
  have hu : postNow D (policy B) ω t=residual D s (B.rule s) := by
    rw [post_eq h (feasible h B) h0]
    unfold residual
    have hc : counts (kind D ω) (left A.toFinset E)=s-deg (B.rule s) := by
      have hr := hp.1.rest.trans hp.2
      ext i
      have hi := congrFun hr i
      rw [Pi.add_apply] at hi
      rw [Pi.sub_apply];omega
    exact congrArg (normal D) hc
  have hr : (∑ e ∈ E, pairReward D ω e)=earn D (B.rule s) := hp.1.pay
  rw [hu,hr]
  exact ⟨B.tight s,B.next s⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
lemma seen_raw (D : Instance n) : Seen (raw D) :=
  ⟨fun i => (arr_meas D i).ennreal_ofReal,fun i => (dep_meas D i).ennreal_ofReal,
    fun i x => measurableSet_eq_fun (kind_meas D i) measurable_const⟩
lemma seen_clip (D : Instance n) {t : ℝ} (ht : 0 ≤ t) :
    @Seen n _ (observableSpace D t) (fun ω => clip (raw D ω) (ENNReal.ofReal t)) := by
  have obs : Measurable[observableSpace D t] (observation D t) := by
    rw [measurable_iff_comap_le];exact le_rfl
  letI : MeasurableSpace RandomSeeds := observableSpace D t
  constructor
  · intro k
    have hm := obs.fst.eval (a:=k)
    have e : (fun ω => (clip (raw D ω) (ENNReal.ofReal t)).a k) =
        fun ω => if ((observation D t ω).1 k).1 then ENNReal.ofReal ((observation D t ω).1 k).2.1 else ⊤ := by
      funext ω
      simp only [clip,raw,arr,cap,observation,ENNReal.ofReal_le_ofReal_iff ht]
      split <;> simp
    rw [e]
    exact Measurable.ite (hm.fst (measurableSet_singleton true)) hm.snd.fst.ennreal_ofReal measurable_const
  · intro k
    have hm := obs.snd.fst.eval (a:=k)
    have e : (fun ω => (clip (raw D ω) (ENNReal.ofReal t)).d k) =
        fun ω => if ((observation D t ω).2.1 k).1 then ENNReal.ofReal ((observation D t ω).2.1 k).2 else ⊤ := by
      funext ω
      simp only [clip,raw,dep,cap,observation,ENNReal.ofReal_le_ofReal_iff ht]
      split <;> simp
    rw [e]
    exact Measurable.ite (hm.fst (measurableSet_singleton true)) hm.snd.ennreal_ofReal measurable_const
  intro k y
  let code := fun a : Option (Fin n) => (a.map Fin.val).getD n
  have hi : Function.Injective code := by intro a b;cases a <;> cases b <;> simp [code] <;> omega
  have he : {ω | (clip (raw D ω) (ENNReal.ofReal t)).ty k=y} =
      {ω | ((observation D t ω).1 k).2.2=code y} := by
    ext ω
    simp only [Set.mem_setOf_eq,clip,raw,arr,kind,observation,ENNReal.ofReal_le_ofReal_iff ht]
    split <;> exact hi.eq_iff.symm
  rw [he]
  exact (obs.fst.eval (a:=k)).snd.snd (measurableSet_singleton _)
lemma adm (B : Bellman D) (hn : 0 < n) : admissible D (policy B) := by
  refine ⟨fun e => (seen_raw D).decides B e,?_,?_⟩
  · intro e t ht
    refine ⟨{ω | time B (clip (raw D ω) (ENNReal.ofReal t)) e ≤ ENNReal.ofReal t},?_,?_⟩
    · letI : MeasurableSpace RandomSeeds := observableSpace D t
      exact measurableSet_le ((seen_clip D ht).decides B e) measurable_const
    filter_upwards [path_ae D hn] with ω h
    exact masked B e h ENNReal.ofReal_ne_top
  filter_upwards [path_ae D hn] with ω h
  exact feasible h B
end Fire
theorem realizes {n : ℕ} (D : Instance n) (hn : 0 < n) (B : Bellman D) :
    ∃ π, admissible D π ∧ stationary D π ∧ follows D π B :=
  ⟨Fire.policy B,Fire.adm B hn,Fire.stationary_rule B hn,Fire.optimal B hn⟩
end DynCore
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t : ℝ}
structure Prior (D : Instance n) (b : Bool) (t : ℝ) (ω η : RandomSeeds) : Prop where
  birth : ∀ k, arr D ω k < t ∨ arr D η k < t →
    arr D ω k = arr D η k ∧ kind D ω k = kind D η k
  leave : ∀ k, dep D ω k < t ∨ dep D η k < t → dep D ω k = dep D η k
  coins : ∀ k l, b = false ∨ arr D ω k < t → ω (k,l+3) = η (k,l+3)
structure Predict {α : Type} [MeasurableSpace α] (D : Instance n) (b : Bool)
    (F : ℝ → RandomSeeds → α) : Prop where
  meas : Measurable (Function.uncurry F)
  inv : ∃ S : Set RandomSeeds, (∀ᵐ ω ∂seedLaw, ω ∈ S) ∧
    ∀ t ω η, ω ∈ S → η ∈ S → Prior D b t ω η → F t ω = F t η
lemma Prior.of_birth {b : Bool} {k : ℕ} (hw : Path D ω) (he : Path D η)
    (h : t ≤ arr D ω k) (h' : t ≤ arr D η k)
    (h1 : ∀ l < k, arr D ω l = arr D η l)
    (h2 : ∀ l < k, kind D ω l = kind D η l)
    (h3 : ∀ l < k, dep D ω l = dep D η l)
    (h4 : ∀ m l, b = false ∨ m < k → ω (m,l+3) = η (m,l+3)) :
    Prior D b t ω η := by
  have hc {m : ℕ} (ha : arr D ω m < t ∨ arr D η m < t) : m < k := by
    rcases ha with hm|hm
    · exact hw.strict.lt_iff_lt.mp (hm.trans_le h)
    · exact he.strict.lt_iff_lt.mp (hm.trans_le h')
  exact ⟨fun m hm => ⟨h1 m (hc hm),h2 m (hc hm)⟩,fun m hm => h3 m (hc
    (hm.imp (lt_of_le_of_lt (dep_ge D hw.pos m)) (lt_of_le_of_lt (dep_ge D he.pos m)))),
    fun m l hm => h4 m l (hm.imp_right (fun hm' => hc (.inl hm')))⟩
lemma Prior.trans {b : Bool} {ζ : RandomSeeds} (h : Prior D b t ω η)
    (e : Prior D b t η ζ) : Prior D b t ω ζ := by
  have hh (k : ℕ) (hh' : arr D ω k < t ∨ arr D ζ k < t) : arr D η k < t := by
    rcases hh' with a|a
    · rwa [← (h.birth k (.inl a)).1]
    rwa [(e.birth k (.inr a)).1]
  refine ⟨fun k hk => ?_,fun k hk => ?_,fun k l hk => (h.coins _ _ hk).trans
    (e.coins _ _ (hk.imp_right fun hm => hh k (.inl hm)))⟩
  · exact ⟨((h.birth k (.inr (hh k hk))).1).trans (e.birth k (.inl (hh k hk))).1,
      ((h.birth k (.inr (hh k hk))).2).trans (e.birth k (.inl (hh k hk))).2⟩
  · have ha : dep D η k < t := by
      rcases hk with a|a
      · rwa [← h.leave k (.inl a)]
      rwa [e.leave k (.inr a)]
    exact (h.leave k (.inr ha)).trans (e.leave k (.inl ha))
lemma Prior.change {b : Bool} {k c : ℕ} (v : ℝ) (hw : Path D ω)
    (he : Path D (setAt (k,c) ω v)) (h : t ≤ arr D ω k)
    (h' : t ≤ arr D (setAt (k,c) ω v) k) (hc : c < 3 ∨ b = true) :
    Prior D b t (setAt (k,c) ω v) ω := by
  apply of_birth he hw h' h
  · exact fun m hm => arr_set D ω v (.inr hm)
  · exact fun m hm => kind_set D ω v (.inr hm.ne)
  · exact fun m hm => dep_set D ω v (.inr hm) (.inr hm.ne) (.inr hm.ne)
  · intro m l hm
    exact Function.update_of_ne (show (m,l+3) ≠ (k,c) by
      simp;rcases hc with hc|hc
      · omega
      · simp [hc] at hm;omega) _ _
lemma Prior.swap {b : Bool} (h : Prior D b t ω η) : Prior D b t η ω :=
  ⟨fun k hk => ⟨(h.birth k hk.symm).1.symm,(h.birth k hk.symm).2.symm⟩,
   fun k hk => (h.leave k hk.symm).symm, fun k l hk =>
     (h.coins k l (hk.imp_right fun a => ((h.birth k (.inr a)).1.symm ▸ a))).symm⟩
lemma birth_comp {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) :
    (∫⁻ ω, F (arr D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (total D) * ∫⁻ t, ∫⁻ ω, (if beginAt D ω k < t ∧ t ≤ arr D ω k
        then F t ω else 0) ∂seedLaw := by
  have hr := total_pos D hn
  simp only [arr_eq]
  refine compensate_le (k,0) hr (begin_meas D k) (fun ω x => begin_set D ω k x) hF.meas ?_
  obtain ⟨S,hS,h⟩ := hF.inv
  filter_upwards [path_ae D hn,refreshed (k,0) ((path_ae D hn).and hS)] with ω hw hω
  filter_upwards [hω] with x hx
  filter_upwards [hω] with y hy hxy
  apply h _ _ _ hy.2 hx.2
  apply Prior.of_birth (k:=k) hy.1 hx.1
  · simp [arr_eq,begin_set,show setAt (k,0) ω y (k,0) = y by simp [setAt],
      (div_le_div_of_nonneg_right hxy.le hr.le)]
  · simp [arr_eq,begin_set,show setAt (k,0) ω x (k,0) = x by simp [setAt]]
  · intro m hm;rw [arr_set D ω y (.inr hm),arr_set D ω x (.inr hm)]
  · intro m hm;rw [kind_set D ω y (.inr hm.ne),kind_set D ω x (.inr hm.ne)]
  · intro m hm
    rw [dep_set D ω y (.inr hm) (.inr hm.ne) (.inr hm.ne),
        dep_set D ω x (.inr hm) (.inr hm.ne) (.inr hm.ne)]
  · intro m l hm; simp [setAt,Function.update_of_ne (show (m,l+3) ≠ (k,(0:ℕ)) by simp)]
lemma windows (h : Path D ω) (t : ℝ) (x : ℝ≥0∞) :
    (∑' k, if beginAt D ω k < t ∧ t ≤ arr D ω k then x else 0) =
      if 0 < t then x else 0 := by
  by_cases ht : 0 < t
  · have he := (h.grows.eventually (eventually_ge_atTop t)).exists
    let k := Nat.find he
    have hk : t ≤ arr D ω k := Nat.find_spec he
    have hb : beginAt D ω k < t := by
      cases eq : k with
      | zero => simpa [beginAt]
      | succ j =>
        change arr D ω j < t
        exact lt_of_not_ge (Nat.find_min he (show j < k by omega))
    rw [if_pos ht,tsum_eq_single k,if_pos ⟨hb,hk⟩]
    intro j hj
    apply if_neg
    rintro ⟨h1,h2⟩
    have hk' : k ≤ j := Nat.find_min' he h2
    cases j with
    | zero => omega
    | succ j =>
      change arr D ω j < t at h1
      exact h1.not_ge (hk.trans (h.strict.monotone (by omega)))
  rw [if_neg ht]
  refine (tsum_congr ?_).trans (tsum_zero (β:=ℕ) (α:=ℝ≥0∞))
  intro k
  apply if_neg;intro hk;exact ht (lt_of_le_of_lt (Finset.sum_nonneg fun j _ =>
    div_nonneg (h.pos (j,0)).le (Finset.sum_nonneg fun i _ => (D.positive i).le)) hk.1)
lemma Predict.at_arr {b : Bool} {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) : Measurable (fun ω => F (arr D ω k) ω) :=
  hF.meas.comp ((arr_meas D k).prodMk measurable_id)
lemma birth_all {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) :
    (∑' k, ∫⁻ ω, F (arr D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (total D) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  let f (k : ℕ) (t : ℝ) (ω : RandomSeeds) :=
    if beginAt D ω k < t ∧ t ≤ arr D ω k then F t ω else 0
  have hm (k : ℕ) : Measurable (Function.uncurry (f k)) := by
    exact Measurable.ite (by measurability) hF.meas measurable_const
  simp_rw [birth_comp hn hF]
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (μ:=volume)
    (f:=fun k t => ∫⁻ ω, f k t ω ∂seedLaw)
    (fun k => ((hm k).lintegral_prod_right).aemeasurable)]
  congr 1
  apply lintegral_congr
  intro t
  rw [←lintegral_tsum (f:=fun k => f k t) (fun k =>
    ((hm k).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [path_ae D hn] with ω hω
  exact windows hω _ _
lemma kind_factor (hn : 0 < n) (k : ℕ) (i : Fin n)
    {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt (k,1) ω u) = G ω) :
    (∫⁻ ω, (if kind D ω k = some i then G ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i / total D) * ∫⁻ ω, G ω ∂seedLaw := by
  let p := fun i => D.arrivalRate i / total D
  let P := fun u => categorical n p (Real.exp (-u)) = some i
  have mp : MeasurableSet {u|P u} :=
    measurableSet_eq_fun (show Measurable (fun u => categorical n p (Real.exp (-u))) by fun_prop)
      measurable_const
  have hr := total_pos D hn
  have hp : unitLaw {u|P u} = ENNReal.ofReal (D.arrivalRate i / total D) := by
    have hprob : (unitLaw {u|P u}).toReal = p i :=
      cat_prob (p:=p) (fun i => (div_pos (D.positive i) hr).le)
        (by unfold p; rw [←Finset.sum_div]; exact div_self hr.ne') i
    rw [show D.arrivalRate i / total D = _ from hprob.symm,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← hp]
  exact factor (k,1) hg h (P:=P) mp
lemma predict_mark {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, F (arr D (setAt (k,1) ω u) k) (setAt (k,1) ω u) =
      F (arr D ω k) ω := by
  obtain ⟨S,hS,h⟩ := hF.inv
  filter_upwards [(path_ae D hn).and hS,refreshed (k,1) ((path_ae D hn).and hS)] with ω hω he
  filter_upwards [he] with u hu
  have eq := arr_set D ω (m:=k) (k:=k) (b:=1) u (.inl (by decide))
  rw [eq]
  exact h _ _ _ hu.2 hω.2 (Prior.change u hω.1 hu.1 le_rfl eq.ge (.inl (by decide)))
lemma birth_type {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => if kind D ω k = some i then F (arr D ω k) ω else 0)
    (fun k => (Measurable.ite (measurableSet_eq_fun (kind_meas D k) measurable_const)
      (hF.at_arr k) measurable_const).aemeasurable)]
  refine (tsum_congr (fun k => kind_factor (D:=D) hn k i (hF.at_arr k) (predict_mark hn hF k))).trans ?_
  rw [ENNReal.tsum_mul_left,birth_all hn hF,←mul_assoc,←ENNReal.ofReal_mul
    (div_pos (D.positive i) (total_pos D hn)).le, div_mul_cancel₀ _ (total_pos D hn).ne']
lemma labelled_factor (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D true F) (i : Fin n) (l : VertexLabel) (x : Flow n) (k : ℕ) :
    (∫⁻ ω, (if kind D ω k = some i ∧ agentLabel D x ω k = l then F (arr D ω k) ω else 0) ∂seedLaw) =
      ((unitLaw.prod unitLaw) {p|labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = l}) *
        ∫⁻ ω, (if kind D ω k = some i then F (arr D ω k) ω else 0) ∂seedLaw := by
  let P := fun u v => labelVertex D x i (Real.exp (-u)) (Real.exp (-v)) = l
  let G (ω : RandomSeeds) := if kind D ω k = some i then F (arr D ω k) ω else 0
  have mg : Measurable G := Measurable.ite (measurableSet_eq_fun (kind_meas D k)
    measurable_const) (hF.at_arr k) measurable_const
  have mp : MeasurableSet {p : ℝ × ℝ | P p.1 p.2} :=
    measurableSet_eq_fun ((label_meas D x i).comp (show Measurable (fun p : ℝ × ℝ =>
      (Real.exp (-p.1),Real.exp (-p.2))) by fun_prop)) measurable_const
  have h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, ∀ᵐ v ∂unitLaw, G (setAt (k,4) (setAt (k,3) ω u) v) = G ω := by
    obtain ⟨S,hS,h⟩ := hF.inv
    have hi (b : ℕ) (hb : 3 ≤ b) : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt (k,b) ω u) = G ω := by
      filter_upwards [(path_ae D hn).and hS,refreshed (k,b) ((path_ae D hn).and hS)] with ω hω he
      filter_upwards [he] with u hu
      have eq := arr_set D ω (m:=k) (k:=k) (b:=b) u (.inl (by omega))
      unfold G
      rw [eq,kind_set D ω u (.inl (by omega)),h _ _ _ hu.2 hω.2
        (Prior.change u hω.1 hu.1 le_rfl eq.ge (.inr rfl))]
    filter_upwards [hi 3 le_rfl, refreshed (k,3) (hi 4 (by decide))] with ω hw hω
    filter_upwards [hw,hω] with u hu he
    filter_upwards [he] with v hv using hv.trans hu
  refine Eq.trans ?_ (factor_pair (k,3) (k,4) (by simp) mg h (P:=P) mp)
  apply lintegral_congr;intro ω
  by_cases e : kind D ω k = some i
  · simp [agentLabel,show arrivalType _ _ _ = some i from e,e,P,G]
  simp [e,G]
lemma birth_label (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D true F) (i : Fin n) (l : VertexLabel) (x : Flow n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i ∧ agentLabel D x ω k = l then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (labelRate D x i l) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => if kind D ω k = some i ∧ agentLabel D x ω k = l
       then F (arr D ω k) ω else 0) (fun k => (Measurable.ite (by measurability)
       (hF.at_arr k) measurable_const).aemeasurable)]
  refine (tsum_congr (labelled_factor hn hF i l x)).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum
    (f:=fun k ω => if kind D ω k = some i then F (arr D ω k) ω else 0)
    (fun k => (Measurable.ite (measurableSet_eq_fun (kind_meas D k) measurable_const)
      (hF.at_arr k) measurable_const).aemeasurable),birth_type hn hF,←mul_assoc,
      labelRate, ENNReal.ofReal_mul (D.positive _).le,
      ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm (ENNReal.ofReal _)]
lemma Prior.obs {q : ℝ} (h : Prior D false t ω η) (hq : q < t) :
    observation D q ω = observation D q η := by
  unfold observation
  congr 1
  · funext k
    by_cases e : arr D ω k < t ∨ arr D η k < t
    · rw [show arrivalTime _ _ _ = _ from (h.birth k e).1,show arrivalType _ _ _ = _ from (h.birth k e).2]
    push Not at e
    simp [show ¬arrivalTime D.toMarkedPoissonData ω k ≤ q from (hq.trans_le e.1).not_ge,
      show ¬arrivalTime D.toMarkedPoissonData η k ≤ q from (hq.trans_le e.2).not_ge]
  · congr 1
    · funext k
      by_cases e : dep D ω k < t ∨ dep D η k < t
      · rw [show departureTime _ _ _ = _ from h.leave k e]
      push Not at e
      simp [show ¬departureTime D ω k ≤ q from (hq.trans_le e.1).not_ge,
        show ¬departureTime D η k ≤ q from (hq.trans_le e.2).not_ge]
    · funext k; exact h.coins _ _ (.inl rfl)
def Earlier (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) (e : ℕ × ℕ) :=
  π e ω < ENNReal.ofReal t
def Fresh (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) (k : ℕ) :=
  ∀ e, e.1 = k ∨ e.2 = k → ¬ Earlier π ω t e
def Adapt (D : Instance n) (b : Bool) (π : MatchingPolicy) : Prop :=
  ∃ S : Set RandomSeeds, (∀ᵐ ω ∂seedLaw, ω ∈ S) ∧
    ∀ t ω η, ω ∈ S → η ∈ S → Prior D b t ω η → ∀ e, Earlier π ω t e ↔ Earlier π η t e
lemma earlier_rat {π : MatchingPolicy} {e : ℕ × ℕ} :
    Earlier π ω t e ↔ ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < t ∧ π e ω ≤ ENNReal.ofReal q := by
  constructor
  · intro h
    have hm := h.trans_le le_top
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (π e ω).toReal < t by
      exact (ENNReal.toReal_lt_of_lt_ofReal h))
    exact ⟨q,by exact_mod_cast (ENNReal.toReal_nonneg.trans hq.le),hq',
      (ENNReal.ofReal_toReal hm.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hq.le)⟩
  · rintro ⟨q,hq,hq',h⟩
    exact lt_of_le_of_lt h (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by exact_mod_cast hq) |>.mpr hq')
lemma adapt {π : MatchingPolicy} (h : admissible D π) : Adapt D false π := by
  let Q := {q : ℚ // 0 ≤ q}
  choose A hA hπ using fun e (q : Q) => h.2.1 e q.val (by exact_mod_cast q.property)
  let S := {ω | ∀ e (q : Q), ω ∈ A e q ↔ π e ω ≤ ENNReal.ofReal q.val}
  refine ⟨S,ae_all_iff.mpr fun e => ae_all_iff.mpr (hπ e),?_⟩
  intro t ω η hw he hp e
  rw [earlier_rat,earlier_rat]
  refine exists_congr fun q => and_congr_right fun hq => and_congr_right fun hq' => ?_
  let r : Q := ⟨q,hq⟩
  obtain ⟨U,hU,ha⟩ := hA e r
  rw [← hw e r,← he e r,←ha,Set.mem_preimage,Set.mem_preimage,hp.obs hq']
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t : ℝ}
  {π : MatchingPolicy} {b : Bool}
def Live (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) (k : ℕ) :=
  kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k ∧ Fresh π ω t k
def liveCount (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if Live D π i t ω k then 1 else 0
def pop (D : Instance n) (π : MatchingPolicy) (t : ℝ) (ω : RandomSeeds) : State n :=
  fun i => ⌊(liveCount D π i t ω).toReal⌋₊
lemma Prior.live (hp : Prior D b t ω η)
    (hπ : ∀ e, Earlier π ω t e ↔ Earlier π η t e) (i : Fin n) (k : ℕ) :
    Live D π i t ω k ↔ Live D π i t η k := by
  have hd : t ≤ dep D ω k ↔ t ≤ dep D η k := by
    by_cases e : dep D ω k < t ∨ dep D η k < t
    · rw [hp.leave k e]
    push Not at e; exact iff_of_true e.1 e.2
  unfold Live Fresh;simp only [hd,hπ]
  by_cases e : arr D ω k < t ∨ arr D η k < t
  · rw [(hp.birth k e).1,(hp.birth k e).2]
  simp only [not_or] at e;simp [e.1,e.2]
lemma fresh_meas (h : admissible D π) (k : ℕ) :
    MeasurableSet {p : ℝ × RandomSeeds | Fresh π p.2 p.1 k} := by
  unfold Fresh Earlier
  have hm := h.1
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (measurableSet_lt ((hm e).comp measurable_snd) (measurable_fst.ennreal_ofReal)).compl
lemma live_meas (h : admissible D π) (i : Fin n) (k : ℕ) :
    MeasurableSet {p : ℝ × RandomSeeds | Live D π i p.1 p.2 k} := by
  unfold Live
  exact (measurableSet_eq_fun ((kind_meas D k).comp measurable_snd) measurable_const).inter
    ((measurableSet_lt ((arr_meas D k).comp measurable_snd) measurable_fst).inter
      ((measurableSet_le measurable_fst ((dep_meas D k).comp measurable_snd)).inter (fresh_meas h k)))
lemma live_predict (h : admissible D π) (ha : Adapt D b π) (i : Fin n) :
    Predict D b (liveCount D π i) := by
  constructor
  · exact Measurable.ennreal_tsum (fun k => Measurable.ite (live_meas h i k)
      measurable_const measurable_const)
  obtain ⟨S,hS,hπ⟩ := ha
  refine ⟨S,hS,fun t ω η hw he hp => ?_⟩
  unfold liveCount;apply tsum_congr;intro k;simp only [hp.live (hπ t ω η hw he hp) i k]
lemma pop_predict (h : admissible D π) (ha : Adapt D b π) :
    Predict D b (pop D π) := by
  constructor
  · apply measurable_pi_iff.mpr;intro i
    exact (live_predict h ha i).meas.ennreal_toReal.nat_floor
  obtain ⟨S,hS,hπ⟩ := ha
  refine ⟨S,hS,fun t ω η hw he hp => ?_⟩
  funext i
  simp only [pop,liveCount,hp.live (hπ t ω η hw he hp) i]
lemma prior_dep {k : ℕ} (i : Fin n) (hm : 0 < μ D i) (x y : ℝ)
    (hxy : x < y) (ht : kind D ω k = some i) :
    Prior D b (arr D ω k + x / μ D i) (setAt (k,2) ω y) (setAt (k,2) ω x) := by
  constructor
  · intro m _
    rw [arr_set D ω y (.inl (by decide)),arr_set D ω x (.inl (by decide)),
      kind_set D ω y (.inl (by decide)),kind_set D ω x (.inl (by decide))]
    exact ⟨rfl,rfl⟩
  · intro m h
    by_cases e : m=k
    · subst m
      have he (z : ℝ) : dep D (setAt (k,2) ω z) k = arr D ω k + z / μ D i := by
        rw [dep_eq ((kind_set D ω z (.inl (by decide))).trans ht),
          arr_set D ω z (.inl (by decide)),show setAt (k,2) ω z (k,2) = z by simp [setAt]]
      rw [he,he] at h
      simp [(div_lt_div_of_pos_right hxy hm).not_gt] at h
    rw [dep_set D ω y (.inl (by decide)) (.inl (by decide)) (.inr e),
        dep_set D ω x (.inl (by decide)) (.inl (by decide)) (.inr e)]
  · intro m l _
    simp [setAt,Function.update_of_ne (show (m,l+3) ≠ (k,(2:ℕ)) by simp)]
lemma death_one (i : Fin n) (k : ℕ)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F)
    (hz : ∀ t ω, F t ω ≠ 0 → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, F (dep D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ t, ∫⁻ ω, F t ω ∂seedLaw := by
  by_cases hm : 0 < μ D i
  case neg =>
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hm), zero_mul]
    refine (lintegral_congr_ae ?_).trans (lintegral_zero)
    exact Eventually.of_forall fun ω => by
      by_contra h
      obtain ⟨h1,h2,_⟩ := hz _ _ h
      exact (dep_dichotomy h1).elim h2.ne.symm hm
  let G (t : ℝ) (ω : RandomSeeds) := if kind D ω k = some i then F t ω else 0
  have mg : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_eq_fun ((kind_meas D k).comp measurable_snd) measurable_const)
      hF.meas measurable_const
  have hp : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      G (arr D ω k + x / μ D i) (setAt (k,2) ω y) =
      G (arr D ω k + x / μ D i) (setAt (k,2) ω x) := by
    obtain ⟨S,hS,h⟩ := hF.inv
    filter_upwards [refreshed (k,2) hS] with ω hw
    filter_upwards [hw] with x hx
    filter_upwards [hw] with y hy hxy
    unfold G
    rw [kind_set D ω y (.inl (by decide)),kind_set D ω x (.inl (by decide))]
    split
    · rename_i he
      exact h _ _ _ hy hx (prior_dep i hm x y hxy he)
    · rfl
  have h := compensate_le (k,2) hm (arr_meas D k) (fun ω x => arr_set D ω x
    (.inl (by decide))) mg hp
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr;intro ω
    unfold G;split
    · rename_i he;rw [dep_eq he]
    · rename_i he;by_contra h;exact he (hz _ _ h).1
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases he : kind D ω k = some i
  · by_cases hc : arr D ω k < t ∧ t ≤ arr D ω k + ω (k,2) / μ D i
    · simp [hc,G,he]
    · rw [if_neg hc];symm;by_contra h
      exact hc (by simpa [dep_eq he] using (hz _ _ h).2)
  · have hs : F t ω = 0 := by by_contra h;exact he (hz _ _ h).1
    simp [G,he,hs]
lemma death_all (i : Fin n) {F : ℕ → ℝ → RandomSeeds → ℝ≥0∞}
    (hF : ∀ k, Predict D b (F k))
    (hz : ∀ k t ω, F k t ω ≠ 0 → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, ∑' k, F k (dep D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ t, ∫⁻ ω, ∑' k, F k t ω ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => F k (dep D ω k) ω)
    (fun k => ((hF k).meas.comp ((dep_meas D k).prodMk measurable_id)).aemeasurable)]
  refine (tsum_congr (fun k => death_one i k (hF k) (hz k))).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (f:=fun k t => ∫⁻ ω, F k t ω ∂seedLaw)
    (fun k => ((hF k).meas.lintegral_prod_right).aemeasurable)]
  congr 1;apply lintegral_congr;intro t
  exact (lintegral_tsum (f:=fun k => F k t)
    (fun k => ((hF k).meas.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
lemma Predict.restrict {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F) (T : ℝ) :
    Predict D b (fun t ω => if t ∈ Set.Ioc 0 T then F t ω else 0) := by
  constructor
  · exact Measurable.ite (measurableSet_Ioc.preimage measurable_fst) hF.meas measurable_const
  obtain ⟨S,hS,h⟩ := hF.inv
  exact ⟨S,hS,fun t ω η hw he hp => by rw [h t ω η hw he hp]⟩
lemma Predict.const (D : Instance n) (b : Bool) (c : ℝ≥0∞) :
    Predict D b (fun _ _ => c) :=
  ⟨measurable_const,Set.univ,Eventually.of_forall (fun _ => trivial),by intros;rfl⟩
lemma Predict.live {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F)
    (h : admissible D π) (ha : Adapt D b π) (i : Fin n) (k : ℕ) :
    Predict D b (fun t ω => if Live D π i t ω k then F t ω else 0) := by
  constructor
  · exact Measurable.ite (live_meas h i k) hF.meas measurable_const
  obtain ⟨S,hS,h1⟩ := hF.inv
  obtain ⟨U,hU,h2⟩ := ha
  refine ⟨S∩U,hS.and hU,fun t ω η hw he hp => ?_⟩
  simp only [h1 t ω η hw.1 he.1 hp, hp.live (h2 t ω η hw.2 he.2 hp) i k]
def span (T : ℝ) := ((volume : Measure ℝ).restrict (Set.Ioc 0 T)).prod seedLaw
instance span_fin (T : ℝ) : IsFiniteMeasure (span T) := by unfold span; infer_instance
lemma span_total (T : ℝ) : span T Set.univ = ENNReal.ofReal T := by
  unfold span;rw [←Set.univ_prod_univ,Measure.prod_prod];simp
lemma span_apply {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (T : ℝ) :
    (∫⁻ t, ∫⁻ ω, (if t ∈ Set.Ioc 0 T then F t ω else 0) ∂seedLaw) =
      ∫⁻ p, F p.1 p.2 ∂span T := by
  unfold span
  refine Eq.trans ?_ (lintegral_prod _ hF.aemeasurable).symm
  rw [←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr;intro t
  by_cases ht : t ∈ Set.Ioc 0 T <;> simp [Set.indicator,ht]
lemma span_birth (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (T : ℝ) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i ∧ arr D ω k ≤ T then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ∫⁻ p, F p.1 p.2 ∂span T := by
  refine Eq.trans ?_ ((birth_type hn (hF.restrict T) i).trans ?_)
  · apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth,ite_and]
  rw [←span_apply hF.meas T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]
lemma span_label (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D true F) (T : ℝ) (i : Fin n) (l : VertexLabel) (x : Flow n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i ∧ agentLabel D x ω k = l ∧ arr D ω k ≤ T
        then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (labelRate D x i l) * ∫⁻ p, F p.1 p.2 ∂span T := by
  refine Eq.trans ?_ ((birth_label hn (hF.restrict T) i l x).trans ?_)
  · apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth,ite_and]
  rw [←span_apply hF.meas T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]
lemma span_death (h : admissible D π) (ha : Adapt D b π)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F) (T : ℝ) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T
        then F (dep D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ p, liveCount D π i p.1 p.2 * F p.1 p.2 ∂span T := by
  have mF : Measurable (Function.uncurry fun t ω => liveCount D π i t ω * F t ω) :=
    (live_predict h ha i).meas.mul hF.meas
  refine Eq.trans ?_ ((death_all i (fun k => (hF.restrict T).live h ha i k) ?_).trans ?_)
  · apply lintegral_congr_ae
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    filter_upwards [path_ae D hn] with ω hw
    apply tsum_congr;intro k
    simp [Set.mem_Ioc, (hw.birth k).trans_le (dep_ge D hw.pos k),ite_and]
  · intro k t ω ht
    by_cases e : Live D π i t ω k
    · exact ⟨e.1,e.2.1,e.2.2.1⟩
    simp [e] at ht
  rw [←span_apply mF T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : t ∈ Set.Ioc 0 T
  · simp only [if_pos ht,liveCount,←ENNReal.tsum_mul_right,ite_mul,one_mul,zero_mul]
  simp [ht]
def births (D : Instance n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if arr D ω k ≤ T then 1 else 0
@[fun_prop] lemma births_meas (D : Instance n) (T : ℝ) : Measurable (births D T) :=
  Measurable.ennreal_tsum fun k => Measurable.ite
    (measurableSet_le (arr_meas D k) measurable_const) measurable_const measurable_const
lemma exp_births (D : Instance n) (hn : 0 < n) (T : ℝ) :
    (∫⁻ ω, births D T ω ∂seedLaw) = ENNReal.ofReal (total D) * ENNReal.ofReal T := by
  have hf := Predict.const D false 1
  refine Eq.trans ?_ ((birth_all hn (hf.restrict T)).trans ?_)
  · refine Eq.trans ?_ (lintegral_tsum (f:=fun k ω =>
      if arr D ω k ∈ Set.Ioc 0 T then (1:ℝ≥0∞) else 0)
      (fun k => ((hf.restrict T).at_arr k).aemeasurable))
    apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    unfold births; apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth]
  congr 1
  refine Eq.trans ?_ ((span_apply hf.meas T).trans ?_)
  · apply lintegral_congr;intro t;apply lintegral_congr;intro ω
    by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]
  simp [span_total]
def born (D : Instance n) (T : ℝ) (ω : RandomSeeds) :=
  Finset.range (arrivalCutoff D ω T)
lemma Path.mem_born (h : Path D ω) {k : ℕ} : k ∈ born D t ω ↔ arr D ω k ≤ t := by
  have he := (h.grows.eventually (eventually_gt_atTop t)).exists
  unfold born arrivalCutoff
  rw [dif_pos he,Finset.mem_range]
  exact ⟨fun hk => not_lt.mp (Nat.find_min he hk),fun ha =>
    h.strict.lt_iff_lt.mp (ha.trans_lt (Nat.find_spec he))⟩
lemma Path.births_eq (h : Path D ω) (T : ℝ) : births D T ω = (born D T ω).card := by
  unfold births
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk => if_neg (mt h.mem_born.mpr hk))]
  simp [Finset.sum_ite_of_true (s:=born D T ω) (p:=fun k => arr D ω k ≤ T)
    (fun _ hk => h.mem_born.mp hk)]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t T : ℝ} {π : MatchingPolicy}
abbrev Edge := ℕ × ℕ
def edges (D : Instance n) (π : MatchingPolicy) (T : ℝ) (ω : RandomSeeds) : Finset Edge :=
  ((born D T ω) ×ˢ (born D T ω)).filter fun e => π e ω ≤ ENNReal.ofReal T
def kindEdges (D : Instance n) (π : MatchingPolicy) (i j : Fin n) (T : ℝ) (ω : RandomSeeds) :=
  (edges D π T ω).filter fun e => kind D ω e.1 = some i ∧ kind D ω e.2 = some j
def bornType (D : Instance n) (i : Fin n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if kind D ω k = some i ∧ arr D ω k ≤ T then 1 else 0
def died (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T then 1 else 0
def diedSet (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) (ω : RandomSeeds) :=
  (born D T ω).filter fun k => Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T
def liveSet (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) :=
  (born D t ω).filter fun k => Live D π i t ω k
lemma Path.edges_iff (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (e : Edge) :
    e ∈ edges D π T ω ↔ π e ω ≤ ENNReal.ofReal T := by
  simp only [edges,Finset.mem_filter,Finset.mem_product,h.mem_born]
  refine and_iff_right_of_imp fun he => ?_
  have h' := hf.1 e (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hT] at hs
  exact ⟨h'.2.1.2.1.trans hs,h'.2.2.2.1.trans hs⟩
lemma edge_finite {e : Edge} (he : e ∈ edges D π T ω) : π e ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Finset.mem_filter.mp he).2
lemma edge_lt (hf : feasiblePath D π ω) {e : Edge} (he : e ∈ edges D π T ω) :
    e.1 < e.2 := (hf.1 e (edge_finite he)).1
lemma inj_fst (hf : feasiblePath D π ω) :
    Set.InjOn Prod.fst (↑(edges D π T ω) : Set Edge) :=
  fun e he f hf' eq => hf.2 e f (edge_finite he) (edge_finite hf') (.inl eq)
lemma inj_snd (hf : feasiblePath D π ω) :
    Set.InjOn Prod.snd (↑(edges D π T ω) : Set Edge) :=
  fun e he f hf' eq => hf.2 e f (edge_finite he) (edge_finite hf') (.inr (.inr (.inr eq)))
lemma edges_card (hf : feasiblePath D π ω) :
    (edges D π T ω).card ≤ (born D T ω).card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ he => ?_) (inj_fst hf)
  exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
lemma Path.kindEdges_count (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (i j : Fin n) :
    matchCount D π i j T ω = (kindEdges D π i j T ω).card := by
  let s := kindEdges D π i j T ω
  have he (e : Edge) : typedPair D ω e i j ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal T ↔ e ∈ s := by
    simp only [s,kindEdges,Finset.mem_filter]
    constructor
    · exact fun ha => ⟨(h.edges_iff hf hT e).mpr ha.2.2,ha.1.2⟩
    rintro ⟨he,hs⟩
    exact ⟨⟨edge_lt hf he,hs⟩,edge_finite he,(h.edges_iff hf hT e).mp he⟩
  unfold matchCount
  simp only [he]
  rw [tsum_eq_sum (s:=s) (fun _ e => if_neg e)]
  simp [s]
lemma Path.live_count (h : Path D ω) (π : MatchingPolicy) (i : Fin n) (t : ℝ) :
    liveCount D π i t ω = (liveSet D π i t ω).card := by
  unfold liveCount liveSet
  rw [tsum_eq_sum (s:=born D t ω) (fun k hk =>
    if_neg (fun (e : Live D π i t ω k) => hk (h.mem_born.mpr e.2.1.le))),←Finset.sum_filter]
  simp
lemma Path.died_count (h : Path D ω) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :
    died D π i T ω = (diedSet D π i T ω).card := by
  unfold died diedSet
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk =>
    if_neg (fun (e : Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T) =>
      hk (h.mem_born.mpr (e.1.2.1.le.trans e.2)))),←Finset.sum_filter]
  simp
lemma Path.born_count (h : Path D ω) (i : Fin n) (T : ℝ) :
    bornType D i T ω = ((born D T ω).filter fun k => kind D ω k = some i).card := by
  unfold bornType
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk =>
    if_neg (fun (e : kind D ω k = some i ∧ arr D ω k ≤ T) => hk (h.mem_born.mpr e.2)))]
  simp only [← h.mem_born,←Finset.sum_filter]
  simp;congr 1;ext k;simp;tauto
lemma Path.pop_eq (h : Path D ω) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :
    pop D π T ω i = (liveSet D π i T ω).card := by simp [pop,h.live_count]
lemma live_mem (h : Path D ω) {k : ℕ} {i : Fin n} :
    k ∈ liveSet D π i t ω ↔ Live D π i t ω k :=
  Finset.mem_filter.trans (and_iff_right_of_imp fun hl => h.mem_born.mpr hl.2.1.le)
lemma earlier_real {e : Edge} (hne : π e ω ≠ ⊤) :
    Earlier π ω t e ↔ (π e ω).toReal < t := by
  unfold Earlier
  exact ⟨ENNReal.toReal_lt_of_lt_ofReal,fun ht => by
    simpa [ENNReal.ofReal_toReal hne] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr ht⟩
lemma edge_live (h : Path D ω) (hf : feasiblePath D π ω) {e : Edge}
    (he : e ∈ edges D π T ω) {i : Fin n} (hi : kind D ω e.1 = some i) :
    Live D π i (arr D ω e.2) ω e.1 := by
  have hn := edge_finite he
  obtain ⟨hlt,ha,hb⟩ := hf.1 e hn
  have hk := h.strict hlt
  have hb' := hb.2.1
  refine ⟨hi,hk,?_,?_⟩
  · obtain ⟨j,hj,hd⟩ := ha.2.2
    rcases hd with hd|hd
    · exact hb'.trans hd.le
    exact False.elim (hk.not_ge (hb'.trans hd.2.le))
  intro f hfe hp
  have hm : π f ω ≠ ⊤ := (lt_of_lt_of_le hp le_top).ne
  have ee : f=e := hf.2 f e hm hn (hfe.imp_right fun h' => .inr (.inl h'))
  subst f
  exact hb'.not_gt ((earlier_real hn).mp hp)
lemma prevented (hf : feasiblePath D π ω) {e : Edge} (he : e ∈ edges D π T ω)
    {k : ℕ} (hk : e.1 = k ∨ e.2 = k) {i : Fin n} :
    k ∉ diedSet D π i T ω := by
  intro hd
  have hl := (Finset.mem_filter.mp hd).2.1
  have hn := edge_finite he
  obtain ⟨hlt,ha,hb⟩ := hf.1 e hn
  have hp : present D ω (π e ω).toReal k := hk.elim (fun eq => eq ▸ ha) (fun eq => eq ▸ hb)
  obtain ⟨j,hj,hlt⟩ := hp.2.2
  apply hl.2.2.2 e hk
  apply (earlier_real hn).mpr
  rcases hlt with hlt|hlt
  · exact hlt
  exact hlt.2.trans_lt hl.2.1
lemma capacity (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (i : Fin n) :
    (∑ j, matchCount D π j i T ω) + (∑ j, matchCount D π i j T ω) +
      died D π i T ω ≤ bornType D i T ω := by
  let E := edges D π T ω
  let I := E.filter fun e => kind D ω e.2 = some i
  let O := E.filter fun e => kind D ω e.1 = some i
  let A := I.image Prod.snd
  let B := O.image Prod.fst
  let C := diedSet D π i T ω
  have hA : (∑ j, (kindEdges D π j i T ω).card) = A.card := by
    unfold A
    rw [Finset.card_image_of_injOn ((inj_snd hf).mono (Finset.filter_subset _ _))]
    have eq (j) : kindEdges D π j i T ω = I.filter (fun e => kind D ω e.1 = some j) := by
      ext e;simp [kindEdges,I,E];tauto
    simp_rw [eq,Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.card_filter];refine (Finset.sum_const_nat (m:=1) ?_).trans (Nat.mul_one _)
    intro e he;obtain ⟨j,hj⟩ := h.typ e.1;simp [hj]
  have hB : (∑ j, (kindEdges D π i j T ω).card) = B.card := by
    unfold B
    rw [Finset.card_image_of_injOn ((inj_fst hf).mono (Finset.filter_subset _ _))]
    have eq (j) : kindEdges D π i j T ω = O.filter (fun e => kind D ω e.2 = some j) := by
      ext e;simp [kindEdges,O,E];tauto
    simp_rw [eq,Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.card_filter];refine (Finset.sum_const_nat (m:=1) ?_).trans (Nat.mul_one _)
    intro e he;obtain ⟨j,hj⟩ := h.typ e.2;simp [hj]
  have ab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k ha hb
    obtain ⟨e,he,ee⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf',ef⟩ := Finset.mem_image.mp hb
    have he' := (Finset.mem_filter.mp he).1
    have hf'' := (Finset.mem_filter.mp hf').1
    have eq := hf.2 e f (edge_finite he') (edge_finite hf'') (.inr (.inr (.inl (ee.trans ef.symm))))
    subst f
    exact (edge_lt hf he').ne (ef.trans ee.symm)
  have abc : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro k hk
    rcases Finset.mem_union.mp hk with ha|hb
    · obtain ⟨e,he,ee⟩ := Finset.mem_image.mp ha
      exact prevented hf (Finset.mem_filter.mp he).1 (.inr ee)
    · obtain ⟨e,he,ee⟩ := Finset.mem_image.mp hb
      exact prevented hf (Finset.mem_filter.mp he).1 (.inl ee)
  simp only [h.kindEdges_count hf hT, h.died_count,h.born_count,←Nat.cast_sum,hA,hB]
  rw [←Nat.cast_add,←Nat.cast_add,←Finset.card_union_of_disjoint ab,
      ←Finset.card_union_of_disjoint abc,Nat.cast_le]
  apply Finset.card_le_card
  intro k hk
  rcases Finset.mem_union.mp hk with hk|hc
  · rcases Finset.mem_union.mp hk with ha|hb
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨he',hkind⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he').1).2,hkind⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨he',hkind⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he').1).1,hkind⟩
  obtain ⟨he',hkind⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨he',hkind.1.1⟩
lemma acceptance (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (i j : Fin n) :
    matchCount D π i j T ω ≤
    ∑' k, if kind D ω k = some j ∧ arr D ω k ≤ T then liveCount D π i (arr D ω k) ω else 0 := by
  let E := kindEdges D π i j T ω
  let f (k : ℕ) := if kind D ω k = some j ∧ arr D ω k ≤ T then liveCount D π i (arr D ω k) ω else 0
  rw [h.kindEdges_count hf hT]
  refine le_trans ?_ (ENNReal.sum_le_tsum (E.image Prod.snd))
  change (E.card : ℝ≥0∞) ≤ ∑ k ∈ E.image Prod.snd, f k
  rw [Finset.sum_image (s:=E) (f:=f) ((inj_snd hf).mono (Finset.filter_subset _ _))]
  conv_lhs => rw [← nsmul_one,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp he
  have h4 := h.mem_born.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
  unfold f
  rw [if_pos ⟨h3,h4⟩,h.live_count]
  exact_mod_cast Finset.card_pos.mpr ⟨e.1,(live_mem h).mpr (edge_live h hf h1 h2)⟩
abbrev M (D : Instance n) (π : MatchingPolicy) (i j : Fin n) (T : ℝ) :=
  ∫⁻ ω, matchCount D π i j T ω ∂seedLaw
abbrev L (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :=
  ∫⁻ p, liveCount D π i p.1 p.2 ∂span T
lemma match_meas (h : admissible D π) (i j : Fin n) (T : ℝ) :
    Measurable (matchCount D π i j T) := by
  have hm := h.1
  unfold matchCount typedPair
  refine Measurable.ennreal_tsum (fun e => Measurable.ite ?_ measurable_const measurable_const)
  have hi := kind_meas D e.1;have hj := kind_meas D e.2
  simp only [kind] at hi hj;measurability
lemma died_meas (h : admissible D π) (i : Fin n) (T : ℝ) :
    Measurable (died D π i T) := by
  refine Measurable.ennreal_tsum (fun k => Measurable.ite ?_ measurable_const measurable_const)
  exact ((live_meas h i k).preimage ((dep_meas D k).prodMk measurable_id)).inter
    (measurableSet_le (dep_meas D k) measurable_const)
lemma L_finite (D : Instance n) (π : MatchingPolicy) (i : Fin n) (T : ℝ) :
    L D π i T ≠ ⊤ := by
  have hm : ∀ᵐ p ∂span T, p.1 ≤ T := by
    have hp : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), t ≤ T :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.2
    exact Measure.quasiMeasurePreserving_fst.ae hp
  have hle : L D π i T ≤ ∫⁻ p, births D T p.2 ∂span T := by
    apply lintegral_mono_ae
    filter_upwards [hm] with p hp
    unfold births liveCount
    apply ENNReal.tsum_le_tsum;intro k;split
    · rename_i h;rw [if_pos (h.2.1.le.trans hp)]
    exact bot_le
  refine ne_top_of_le_ne_top ?_ hle
  unfold span
  rw [lintegral_prod (fun p => births D T p.2)
    ((births_meas D T).comp measurable_snd).aemeasurable]
  simp [exp_births D (Nat.zero_lt_of_lt i.isLt)]
  finiteness
lemma capacity_exp (h : admissible D π) (hT : 0 ≤ T) (i : Fin n) :
    (∑ j, M D π j i T) + (∑ j, M D π i j T) + ENNReal.ofReal (μ D i) * L D π i T ≤
      ENNReal.ofReal (D.arrivalRate i) * ENNReal.ofReal T := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have he : (∫⁻ ω, died D π i T ω ∂seedLaw) = ENNReal.ofReal (μ D i) * L D π i T := by
    simpa [died,L] using span_death h (adapt h) (Predict.const D false 1) T i
  have hb : (∫⁻ ω, bornType D i T ω ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ENNReal.ofReal T := by
    simpa [bornType,span_total] using span_birth hn (Predict.const D false 1) T i
  rw [←he,←hb]
  have ha : (∫⁻ ω, (∑ j, matchCount D π j i T ω) + (∑ j, matchCount D π i j T ω) +
        died D π i T ω ∂seedLaw) ≤ ∫⁻ ω, bornType D i T ω ∂seedLaw := by
    apply lintegral_mono_ae;filter_upwards [path_ae D hn,h.2.2] with ω hω hf using capacity hω hf hT i
  rw [lintegral_add_right _ (died_meas h i T),lintegral_add_left
    (Finset.measurable_fun_sum _ (fun j _ => match_meas h j i T)),
    lintegral_finsetSum _ (fun j _ => match_meas h j i T),
    lintegral_finsetSum _ (fun j _ => match_meas h i j T)] at ha
  exact ha
lemma accept_exp (h : admissible D π) (hT : 0 ≤ T) (i j : Fin n) :
    M D π i j T ≤ ENNReal.ofReal (D.arrivalRate j) * L D π i T := by
  have hn := Nat.zero_lt_of_lt i.isLt
  unfold L;rw [←span_birth hn (live_predict h (adapt h) i) T j]
  apply lintegral_mono_ae
  filter_upwards [path_ae D hn,h.2.2] with ω hω hf using acceptance hω hf hT i j
lemma M_finite (h : admissible D π) (hT : 0 ≤ T) (i j : Fin n) : M D π i j T ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L_finite _ _ _ _)) (accept_exp h hT i j)
lemma μ_nonneg (D : Instance n) (i : Fin n) : 0 ≤ μ D i := by
  cases e : D.lifetime i with
  | immediate => simp [μ,e,finiteDeathRate]
  | exponential r hr => simpa [μ,e,finiteDeathRate] using hr.le
lemma immediate_live {i : Fin n} (hi : D.lifetime i = .immediate) (t : ℝ)
    (π : MatchingPolicy) (ω : RandomSeeds) : liveCount D π i t ω = 0 := by
  have e (k : ℕ) : ¬ Live D π i t ω k := by
    intro h
    have he := dep_eq h.1
    simp [μ,hi,finiteDeathRate] at he
    exact h.2.1.not_ge (h.2.2.1.trans he.le)
  simp [liveCount,e]
lemma cap_real (h : admissible D π) (hT : 0 ≤ T) (i : Fin n) :
    (∑ j, expectedMatchCount D π j i T) + (∑ j, expectedMatchCount D π i j T)
      + μ D i * (L D π i T).toReal ≤ D.arrivalRate i * T := by
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (capacity_exp h hT i)
  have f1 : ∑ j, M D π j i T ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => M_finite h hT j i)
  have f2 : ∑ j, M D π i j T ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => M_finite h hT i j)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨f1,f2⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L_finite _ _ _ _)),
    ENNReal.toReal_add f1 f2,
    ENNReal.toReal_sum (fun j _ => M_finite h hT j i),
    ENNReal.toReal_sum (fun j _ => M_finite h hT i j),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (μ_nonneg _ _),ENNReal.toReal_ofReal (D.positive _).le,
    ENNReal.toReal_ofReal hT] at he
  exact he
def empirical (D : Instance n) (π : MatchingPolicy) (T : ℝ) : Flow n where
  edge i j := expectedMatchCount D π i j T / T
  abandon i := D.arrivalRate i - ((∑ j, expectedMatchCount D π j i T) +
    (∑ j, expectedMatchCount D π i j T)) / T
  unused _ := 0
lemma empirical_feasible (h : admissible D π) (hT : 0 < T) : rbFeasible D (empirical D π T) := by
  have he (i) : μ D i * (L D π i T).toReal / T ≤ (empirical D π T).abandon i := by
    simp only [empirical]
    rw [le_sub_iff_add_le,←add_div,div_le_iff₀ hT,add_comm]
    exact cap_real h hT.le i
  refine ⟨fun i j => div_nonneg ENNReal.toReal_nonneg hT.le,
    fun i => (div_nonneg (mul_nonneg (μ_nonneg D i) ENNReal.toReal_nonneg) hT.le).trans (he i),
    fun i => ?_,fun i j => ?_,fun i => rfl⟩
  · simp only [incoming,outgoing,empirical,← Finset.sum_div,←add_div]; ring
  have ha := accept_exp h hT.le i j
  cases e : D.lifetime i with
  | immediate =>
    have hz : L D π i T = 0 := by simp [L,immediate_live e]
    rw [hz,mul_zero] at ha
    change (M D π i j T).toReal/T = 0
    simp [le_zero_iff.mp ha]
  | exponential r hr =>
    have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L_finite _ _ _ _)) ha
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.positive _).le] at hc
    change r * ((M D π i j T).toReal/T) ≤ D.arrivalRate j * _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he i) (D.positive j).le)
    simp only [μ,e,finiteDeathRate]
    calc
      _ ≤ r * (D.arrivalRate j * (L D π i T).toReal / T) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hT.le) hr.le
      _ = _ := by ring
def signed (b : Bool) (r : ℝ) := ENNReal.ofReal (if b then r else -r)
lemma part_split (h : Path D ω) (π : MatchingPolicy) (T : ℝ) (b : Bool) :
    accumulatedRewardPart D π b T ω =
      ∑ i, ∑ j, signed b (D.reward i j) * matchCount D π i j T ω := by
  unfold accumulatedRewardPart matchCount
  simp only [←ENNReal.tsum_mul_left,←Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr;intro e
  obtain ⟨i,hi⟩ := h.typ e.1
  obtain ⟨j,hj⟩ := h.typ e.2
  unfold kind at hi hj
  by_cases hc : e.1 < e.2 ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal T
  · simp [hc.1,hc.2.1,hc.2.2,pairReward,typedPair,hi,hj,signed,ite_and]
  · by_cases he : e.1 < e.2
    · have := not_and.mp hc he
      simp [he,this,typedPair,and_assoc]
    simp [he,typedPair]
lemma part_exp (hn : 0 < n) (h : admissible D π) (T : ℝ) (b : Bool) :
    (∫⁻ ω, accumulatedRewardPart D π b T ω ∂seedLaw) =
      ∑ i, ∑ j, signed b (D.reward i j) * M D π i j T := by
  have hm (i j) : Measurable (fun ω => signed b (D.reward i j) * matchCount D π i j T ω) :=
    measurable_const.mul (match_meas h i j T)
  rw [lintegral_congr_ae ((path_ae D hn).mono (fun ω hω => part_split hω π T b)),
    lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hm i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ (fun j _ => hm i j)]
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (match_meas h i j T)
lemma ereal_real {x : ℝ≥0∞} (hx : x ≠ ⊤) : x.toEReal = (x.toReal : EReal) := by
  rw [←EReal.toReal_coe_ennreal,EReal.coe_toReal
    (mt EReal.coe_ennreal_eq_top_iff.mp hx) (EReal.coe_ennreal_ne_bot _)]
lemma reward_exp (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    expectedReward D π T =
      ((∑ i, ∑ j, D.reward i j * expectedMatchCount D π i j T : ℝ) : EReal) := by
  have hf (b : Bool) (i j) : signed b (D.reward i j) * M D π i j T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M_finite h hT i j)
  have he (b : Bool) : (∫⁻ ω, accumulatedRewardPart D π b T ω ∂seedLaw).toEReal =
      ((∑ i, ∑ j, max (if b then D.reward i j else -D.reward i j) 0 *
        expectedMatchCount D π i j T : ℝ) : EReal) := by
    rw [part_exp hn h,ereal_real (ENNReal.sum_ne_top.mpr
      fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hf b i j)]
    simp only [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hf b i j),
      ENNReal.toReal_sum (fun j _ => hf b _ j), ENNReal.toReal_mul]
    simp [signed, ENNReal.toReal_ofReal',M,expectedMatchCount]
  unfold expectedReward
  rw [he,he,←EReal.coe_sub,←Finset.sum_sub_distrib]
  congr 1;refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Bool.false_eq_true,↓reduceIte,←sub_mul]
  congr 1; rcases le_total 0 (D.reward i j) with hp|hp
  · simp [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp)]
  simp [max_eq_right hp,max_eq_left (neg_nonneg.mpr hp)]
theorem optimal_le_rb (D : Instance n) (hn : 0 < n) : optimalReward D ≤ rbValue D := by
  apply iSup_le
  rintro ⟨π,h⟩
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  refine le_trans ?_ (le_iSup (fun x : {x : Flow n // rbFeasible D x} =>
    (flowReward D x.val : EReal)) ⟨empirical D π T, empirical_feasible h hT⟩)
  dsimp only
  rw [reward_exp hn h hT.le,←EReal.coe_mul,EReal.coe_le_coe_iff]
  apply le_of_eq
  simp only [empirical,flowReward,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
def paid (D : Instance n) (π : MatchingPolicy) (T : ℝ) (ω : RandomSeeds) :=
  ∑ e ∈ edges D π T ω, pairReward D ω e
lemma paid_sum (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    paid D π T ω = ∑ i, ∑ j, D.reward i j * (matchCount D π i j T ω).toReal := by
  simp only [h.kindEdges_count hf hT, ENNReal.toReal_natCast,kindEdges]
  have e (i j) : D.reward i j * (((edges D π T ω).filter fun e =>
      kind D ω e.1 = some i ∧ kind D ω e.2 = some j).card : ℝ) =
      ∑ e ∈ edges D π T ω, if kind D ω e.1 = some i ∧ kind D ω e.2 = some j
        then D.reward i j else 0 := by rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [e,Finset.sum_comm (s:=Finset.univ) (t:=edges D π T ω)]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨i,hi⟩ := h.typ e.1
  obtain ⟨j,hj⟩ := h.typ e.2
  unfold kind at hi hj
  simp [pairReward,kind,hi,hj,ite_and]
lemma paid_ae (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    paid D π T =ᵐ[seedLaw] fun ω => ∑ i, ∑ j, D.reward i j * (matchCount D π i j T ω).toReal := by
  filter_upwards [path_ae D hn,h.2.2] with ω hω hf using paid_sum hω hf hT
lemma integr_match (h : admissible D π) (hT : 0 ≤ T) (i j : Fin n) :
    Integrable (fun ω => D.reward i j * (matchCount D π i j T ω).toReal) seedLaw :=
  (integrable_toReal_of_lintegral_ne_top (match_meas h i j T).aemeasurable
    (M_finite h hT i j)).const_mul _
lemma integr_paid (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    Integrable (paid D π T) seedLaw :=
  (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integr_match h hT i j).congr (paid_ae hn h hT).symm
lemma reward_paid (hn : 0 < n) (h : admissible D π) (hT : 0 ≤ T) :
    expectedReward D π T = ((∫ ω, paid D π T ω ∂seedLaw : ℝ) : EReal) := by
  rw [reward_exp hn h hT, integral_congr_ae (paid_ae hn h hT),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => integr_match h hT i j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integr_match h hT i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_toReal (match_meas h i j T).aemeasurable
    (ae_lt_top (match_meas h i j T) (M_finite h hT i j))]
  rfl
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t T : ℝ} {π : MatchingPolicy} {b : Bool}
abbrev Point := ℝ × RandomSeeds
structure Transfer (T : ℝ) (X : RandomSeeds → ℝ) (Y : Point → ℝ) : Prop where
  lhs : Integrable X seedLaw
  rhs : Integrable Y (span T)
  eq : (∫ ω, X ω ∂seedLaw) = ∫ p, Y p ∂span T
def tally (D : Instance n) (T : ℝ) (p : ℕ → RandomSeeds → Prop) [∀ k ω, Decidable (p k ω)]
    (Y : ℕ → RandomSeeds → ℝ) (ω : RandomSeeds) :=
  ∑ k ∈ born D T ω, if p k ω then Y k ω else 0
lemma Transfer.sum {ι : Type} [Fintype ι] {X : ι → RandomSeeds → ℝ} {Y : ι → Point → ℝ}
    (h : ∀ i, Transfer T (X i) (Y i)) :
    Transfer T (fun ω => ∑ i, X i ω) (fun p => ∑ i, Y i p) := by
  constructor
  · exact integrable_finsetSum _ fun i _ => (h i).lhs
  · exact integrable_finsetSum _ fun i _ => (h i).rhs
  rw [integral_finsetSum _ (fun i _ => (h i).lhs),integral_finsetSum _ (fun i _ => (h i).rhs)]
  exact Finset.sum_congr rfl fun i _ => (h i).eq
variable {X X' : RandomSeeds → ℝ} {Y Y' : Point → ℝ}
lemma Transfer.add (h : Transfer T X Y) (h' : Transfer T X' Y') :
    Transfer T (fun ω => X ω + X' ω) (fun p => Y p + Y' p) := by
  refine ⟨h.lhs.add h'.lhs,h.rhs.add h'.rhs,?_⟩
  rw [integral_add h.lhs h'.lhs,integral_add h.rhs h'.rhs,h.eq,h'.eq]
lemma Transfer.sub (h : Transfer T X Y) (h' : Transfer T X' Y') :
    Transfer T (fun ω => X ω - X' ω) (fun p => Y p - Y' p) := by
  refine ⟨h.lhs.sub h'.lhs,h.rhs.sub h'.rhs,?_⟩
  rw [integral_sub h.lhs h'.lhs,integral_sub h.rhs h'.rhs,h.eq,h'.eq]
lemma Transfer.congr (h : Transfer T X Y) (e : X =ᵐ[seedLaw] X') (f : Y =ᵐ[span T] Y') :
    Transfer T X' Y' :=
  ⟨h.lhs.congr e,h.rhs.congr f,by rw [←integral_congr_ae e,h.eq,integral_congr_ae f]⟩
lemma transfer_nn {A : RandomSeeds → ℝ≥0∞} {B : Point → ℝ≥0∞}
    (ma : Measurable A) (mb : Measurable B)
    (hf : (∫⁻ ω, A ω ∂seedLaw) ≠ ⊤)
    (h : (∫⁻ ω, A ω ∂seedLaw) = ∫⁻ p, B p ∂span T) :
    Transfer T (fun ω => (A ω).toReal) (fun p => (B p).toReal) := by
  have hg := h ▸ hf
  refine ⟨integrable_toReal_of_lintegral_ne_top ma.aemeasurable hf,
    integrable_toReal_of_lintegral_ne_top mb.aemeasurable hg,?_⟩
  rw [integral_toReal ma.aemeasurable (ae_lt_top ma hf),
    integral_toReal mb.aemeasurable (ae_lt_top mb hg),h]
lemma predict_signed {F : ℝ → RandomSeeds → ℝ} (hF : Predict D b F) (s : Bool) :
    Predict D b (fun t ω => signed s (F t ω)) := by
  obtain ⟨hm,S,hS,h⟩ := hF
  constructor
  · cases s
    · exact hm.neg.ennreal_ofReal
    · exact hm.ennreal_ofReal
  exact ⟨S,hS,fun t ω η hw he hp => by rw [h t ω η hw he hp]⟩
lemma signed_real (x : ℝ) : (signed true x).toReal - (signed false x).toReal = x := by
  simp [signed,ENNReal.toReal_ofReal']
lemma transfer_signed (hn : 0 < n) (D : Instance n) (T : ℝ)
    (P : ℕ → RandomSeeds → Prop) [∀ k ω, Decidable (P k ω)] (mp : ∀ k, MeasurableSet {ω|P k ω})
    (hp : ∀ ω, Path D ω → ∀ k, P k ω → arr D ω k ≤ T)
    (F : ℕ → RandomSeeds → ℝ) (mf : ∀ k, Measurable (F k))
    (hb : ∃ R, ∀ k ω, |F k ω| ≤ R)
    (B : Bool → Point → ℝ≥0∞) (mb : ∀ s, Measurable (B s))
    (law : ∀ s, (∫⁻ ω, ∑' k, (if P k ω then signed s (F k ω) else 0) ∂seedLaw) =
      ∫⁻ p, B s p ∂span T)
    (he : ∀ᵐ p ∂span T, (B true p).toReal - (B false p).toReal = Y p) :
    Transfer T (tally D T P F) Y := by
  let A (s : Bool) (ω : RandomSeeds) :=
    ∑' k, if P k ω then signed s (F k ω) else 0
  have ma (s) : Measurable (A s) := by
    refine Measurable.ennreal_tsum (fun k => Measurable.ite (mp k) ?_ measurable_const)
    cases s
    · exact (mf k).neg.ennreal_ofReal
    · exact (mf k).ennreal_ofReal
  have eq (s) (ω) (hω : Path D ω) :
      A s ω = ∑ k ∈ born D T ω, if P k ω then signed s (F k ω) else 0 :=
    tsum_eq_sum fun k hk => if_neg fun h => hk (hω.mem_born.mpr (hp ω hω k h))
  obtain ⟨R,hR⟩ := hb
  have tr (s) : Transfer T (fun ω => (A s ω).toReal) (fun p => (B s p).toReal) := by
    refine transfer_nn (ma s) (mb s) ?_ (law s)
    have le : (∫⁻ ω, A s ω ∂seedLaw) ≤ ∫⁻ ω, births D T ω * ENNReal.ofReal R ∂seedLaw := by
      apply lintegral_mono_ae;filter_upwards [path_ae D hn] with ω hω
      rw [eq s ω hω,hω.births_eq,←nsmul_eq_mul,←Finset.sum_const]
      apply Finset.sum_le_sum;intro k _
      split
      · apply ENNReal.ofReal_le_ofReal;split
        · exact (le_abs_self _).trans (hR k ω)
        · exact (neg_le_abs _).trans (hR k ω)
      exact bot_le
    rw [lintegral_mul_const _ (births_meas D T),exp_births D hn] at le
    exact ne_top_of_le_ne_top (by finiteness) le
  refine ((tr true).sub (tr false)).congr ?_ he
  filter_upwards [path_ae D hn] with ω hω
  have hfin (s k) : (if P k ω then signed s (F k ω) else 0) ≠ ⊤ := by
    unfold signed;split <;>simp
  simp only [eq _ ω hω, ENNReal.toReal_sum (fun k _ => hfin true k),
    ENNReal.toReal_sum (fun k _ => hfin false k),←Finset.sum_sub_distrib,tally]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : P k ω <;> simp [h,signed_real]
variable {F : ℝ → RandomSeeds → ℝ}
lemma transfer_birth (T : ℝ) (i : Fin n) (hF : Predict D b F) (hb : ∃ R, ∀ t ω, |F t ω| ≤ R) :
    Transfer T (tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
      (fun k ω => F (arr D ω k) ω)) (fun p => D.arrivalRate i * F p.1 p.2) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨R,h⟩ := hb
  refine transfer_signed hn D T _ (fun k => by measurability) (fun _ _ _ hp => hp.2)
    _ (fun k => hF.meas.comp ((arr_meas D k).prodMk measurable_id)) ⟨R,fun _ ω => h _ ω⟩
    (fun s p => ENNReal.ofReal (D.arrivalRate i) * signed s (F p.1 p.2))
      (fun s => measurable_const.mul (predict_signed hF s).meas) ?_ ?_
  · intro s
    exact (span_birth hn (predict_signed hF s) T i).trans (lintegral_const_mul _ (predict_signed hF s).meas).symm
  filter_upwards with p
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.positive i).le,
    ←mul_sub,signed_real]
lemma labelRate_nonneg (D : Instance n) (x : Flow n) (i : Fin n) (l : VertexLabel) :
    0 ≤ labelRate D x i l := mul_nonneg (D.positive i).le ENNReal.toReal_nonneg
lemma transfer_label (T : ℝ) (x : Flow n) (i : Fin n) (l : VertexLabel)
    (hF : Predict D true F) (hb : ∃ R, ∀ t ω, |F t ω| ≤ R) :
    Transfer T (tally D T (fun k ω => kind D ω k = some i ∧ agentLabel D x ω k = l ∧ arr D ω k ≤ T)
      (fun k ω => F (arr D ω k) ω)) (fun p => labelRate D x i l * F p.1 p.2) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨R,h⟩ := hb
  refine transfer_signed hn D T _ (fun k => by measurability) (fun _ _ _ hp => hp.2.2)
    _ (fun k => hF.meas.comp ((arr_meas D k).prodMk measurable_id)) ⟨R,fun _ ω => h _ ω⟩
    (fun s p => ENNReal.ofReal (labelRate D x i l) * signed s (F p.1 p.2))
      (fun s => measurable_const.mul (predict_signed hF s).meas) ?_ ?_
  · intro s
    exact (span_label hn (predict_signed hF s) T i l x).trans (lintegral_const_mul _ (predict_signed hF s).meas).symm
  filter_upwards with p
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (labelRate_nonneg _ _ _ _),
    ←mul_sub,signed_real]
variable {Q : ℕ → ℝ → RandomSeeds → Prop}
def census (Q : ℕ → ℝ → RandomSeeds → Prop) (t : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if Q k t ω then 1 else 0
lemma census_pred (hQ : ∀ k, Predict D b (fun t ω => if Q k t ω then (1 : ℝ≥0∞) else 0)) :
    Predict D b (census Q) := by
  constructor
  · exact Measurable.ennreal_tsum (fun k => (hQ k).meas)
  choose S hS h using fun k => (hQ k).inv
  exact ⟨{ω | ∀ k, ω ∈ S k},ae_all_iff.mpr hS,fun t ω η hw he hp =>
    tsum_congr fun k => h k t _ _ (hw k) (he k) hp⟩
lemma Predict.mul {F G : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (hG : Predict D b G) :
    Predict D b (fun t ω => F t ω * G t ω) := by
  obtain ⟨S,hS,h⟩ := hF.inv
  obtain ⟨U,hU,h'⟩ := hG.inv
  exact ⟨hF.meas.mul hG.meas,S∩U,hS.and hU,fun t ω η hw he hp =>
    congrArg₂ _ (h t ω η hw.1 he.1 hp) (h' t ω η hw.2 he.2 hp)⟩
lemma span_marked (i : Fin n) {G : ℝ → RandomSeeds → ℝ≥0∞} (hg : Predict D b G) (T : ℝ)
    (hQ : ∀ k, Predict D b (fun t ω => if Q k t ω then (1 : ℝ≥0∞) else 0))
    (hz : ∀ k t ω, Q k t ω → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, ∑' k, (if Q k (dep D ω k) ω ∧ dep D ω k ≤ T
        then G (dep D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ p, census Q p.1 p.2 * G p.1 p.2 ∂span T := by
  refine Eq.trans ?_ ((death_all i (fun k => (hQ k).mul (hg.restrict T)) ?_).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [path_ae D (Nat.zero_lt_of_lt i.isLt)] with ω hw
    apply tsum_congr;intro k
    simp [Set.mem_Ioc, (hw.birth k).trans_le (dep_ge D hw.pos k),ite_and,ite_mul];split_ifs <;>simp_all
  · intro k t ω ht
    by_cases e : Q k t ω
    · exact hz k t ω e
    simp [e] at ht
  rw [←span_apply ((census_pred hQ).mul hg).meas T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : t ∈ Set.Ioc 0 T
  · simp only [if_pos ht,census,←ENNReal.tsum_mul_right]
  simp [ht]
lemma transfer_death (T : ℝ) (i : Fin n) (hF : Predict D b F) (hb : ∃ R, ∀ t ω, |F t ω| ≤ R)
    (hQ : ∀ k, Predict D b (fun t ω => if Q k t ω then (1 : ℝ≥0∞) else 0))
    (hz : ∀ k t ω, Q k t ω → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    Transfer T (tally D T (fun k ω => Q k (dep D ω k) ω ∧ dep D ω k ≤ T)
      (fun k ω => F (dep D ω k) ω))
      (fun p => μ D i * (census Q p.1 p.2).toReal * F p.1 p.2) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have mp (k : ℕ) : MeasurableSet {ω | Q k (dep D ω k) ω} := by
    have e : {ω | Q k (dep D ω k) ω} =
        {ω | (if Q k (dep D ω k) ω then (1:ℝ≥0∞) else 0) = 1} := by ext;simp
    rw [e]
    exact measurableSet_eq_fun ((hQ k).meas.comp ((dep_meas D k).prodMk measurable_id))
      measurable_const
  obtain ⟨R,h⟩ := hb
  refine transfer_signed hn D T (fun k ω => Q k (dep D ω k) ω ∧ dep D ω k ≤ T) (fun k => (mp k).inter
    (measurableSet_le (dep_meas D k) measurable_const))
    (fun ω hw k hp => (dep_ge D hw.pos k).trans hp.2)
    _ (fun k => hF.meas.comp ((dep_meas D k).prodMk measurable_id)) ⟨R,fun _ ω => h _ ω⟩
    (fun s p => ENNReal.ofReal (μ D i) * (census Q p.1 p.2 * signed s (F p.1 p.2)))
      (fun s => measurable_const.mul ((census_pred hQ).mul (predict_signed hF s)).meas) ?_ ?_
  · intro s
    exact (span_marked i (predict_signed hF s) T hQ hz).trans
      (lintegral_const_mul _ ((census_pred hQ).mul (predict_signed hF s)).meas).symm
  filter_upwards with p
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (μ_nonneg D i),←mul_sub,signed_real,
    mul_assoc]
def survival (D : Instance n) (i : Fin n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k then 1 else 0
lemma survival_meas (D : Instance n) (i : Fin n) (T : ℝ) : Measurable (survival D i T) :=
  Measurable.ennreal_tsum fun k => Measurable.ite (by measurability) measurable_const measurable_const
lemma surv_one (D : Instance n) (i : Fin n) (T : ℝ) (k : ℕ) (hm : 0 < μ D i) :
    (∫⁻ ω, (if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k then (1:ℝ≥0∞) else 0) ∂seedLaw) =
    (∫⁻ ω, (if kind D ω k = some i ∧ arr D ω k ≤ T
        then ENNReal.ofReal (Real.exp (-(μ D i * (T-arr D ω k)))) else 0) ∂seedLaw) := by
  have hg : Measurable (fun ω => if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k
      then (1:ℝ≥0∞) else 0) := Measurable.ite (by measurability) measurable_const measurable_const
  rw [refresh (k,2) hg]
  apply lintegral_congr;intro ω
  simp only [kind_set D ω (k:=k) (b:=2) _ (.inl (by decide)),
    arr_set D ω (k:=k) (b:=2) _ (.inl (by decide))]
  by_cases hi : kind D ω k = some i
  · by_cases ht : arr D ω k ≤ T
    · have e (u : ℝ) : T < dep D (setAt (k,2) ω u) k ↔ μ D i * (T-arr D ω k) < u := by
        rw [dep_eq ((kind_set D ω u (.inl (by decide))).trans hi),
          arr_set D ω u (.inl (by decide)),show setAt (k,2) ω u (k,2) = u by simp [setAt],
          ←sub_lt_iff_lt_add',lt_div_iff₀ hm,mul_comm]
      simp only [hi,ht,true_and,e,if_true]
      rw [←tail (mul_nonneg hm.le (sub_nonneg.mpr ht)),measureReal_def,ENNReal.ofReal_toReal
        (measure_ne_top _ _)]
      let s := Set.Ioi (μ D i * (T - arr D ω k))
      change (∫⁻ u, s.indicator (fun _ => (1:ℝ≥0∞)) u ∂unitLaw) = unitLaw s
      rw [lintegral_indicator measurableSet_Ioi,setLIntegral_const,one_mul]
    simp [ht]
  simp [hi]
lemma surv_time {r : ℝ} (hr : 0 < r) (T : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (-(r * (T-p.1)))) ∂span T) ≤ ENNReal.ofReal (1/r) := by
  rw [span,lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  simp only [lintegral_const,measure_univ,mul_one]
  refine le_trans (lintegral_mono' (Measure.restrict_mono (s:=Set.Ioc 0 T) (s':=Set.Iic T)
    (fun _ h => h.2) le_rfl) le_rfl) ?_
  have e : (fun x => Real.exp (-(r * (T-x)))) =
      (fun x => Real.exp (r*x) / Real.exp (r*T)) := by
    funext x;rw [←Real.exp_sub];congr 1;ring
  simp_rw [show ∀ x, Real.exp (-(r * (T-x))) =
    Real.exp (r*x) / Real.exp (r*T) from congrFun e]
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Iic hr T).div_const _) (Eventually.of_forall fun x => by
      show 0 ≤ _; positivity),integral_div,integral_exp_mul_Iic hr T]
  apply ENNReal.ofReal_le_ofReal;apply le_of_eq;field_simp
lemma surv_bound (D : Instance n) (i : Fin n) (T : ℝ) :
    (∫⁻ ω, survival D i T ω ∂seedLaw) ≤ ENNReal.ofReal (D.arrivalRate i * (1 / μ D i)) := by
  by_cases hm : 0 < μ D i
  case neg =>
    have h (ω : RandomSeeds) (k : ℕ) : ¬(kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k) :=
      fun e => (dep_dichotomy e.1).elim (fun he => e.2.2.not_ge (he.le.trans e.2.1)) hm
    simp [survival,h]
  let F (t : ℝ) (_ : RandomSeeds) := ENNReal.ofReal (Real.exp (-(μ D i * (T-t))))
  have hF : Predict D false F :=
    ⟨by unfold Function.uncurry F;fun_prop,Set.univ,Eventually.of_forall (fun _ => trivial),
      by intros;rfl⟩
  unfold survival
  rw [lintegral_tsum (f:=fun k ω => if kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k
    then (1:ℝ≥0∞) else 0) (fun k => (Measurable.ite (by measurability)
      measurable_const measurable_const).aemeasurable)]
  refine le_of_eq_of_le (tsum_congr (fun k => surv_one D i T k hm)) ?_
  refine le_of_eq_of_le (lintegral_tsum (f:=fun k ω => if kind D ω k = some i ∧ arr D ω k ≤ T
      then F (arr D ω k) ω else 0) (fun k => (Measurable.ite (by measurability)
      (hF.at_arr k) measurable_const).aemeasurable)).symm ?_
  rw [span_birth (Nat.zero_lt_of_lt i.isLt) hF,ENNReal.ofReal_mul (D.positive i).le]
  exact mul_le_mul_right (surv_time hm T) _
lemma Predict.comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] {G : ℝ → RandomSeeds → α}
    (h : Predict D b G) (g : α → β) : Predict D b (fun t ω => g (G t ω)) := by
  obtain ⟨S,hS,hp⟩ := h.inv
  exact ⟨(measurable_of_countable g).comp h.meas, S,hS,fun t ω η hw he h' =>
    congrArg g (hp t ω η hw he h')⟩
def dplus (B : Bellman D) (i : Fin n) (s : State n) := B.V (incr s i) - B.V s
def dminus (B : Bellman D) (i : Fin n) (s : State n) := B.V (decr s i) - B.V s
lemma incr_decr {α : Type} [DecidableEq α] {s : α → ℕ} {i : α} (h : 0 < s i) :
    incr (decr s i) i = s := by
  funext j; by_cases e : j=i
  · subst j; simp [incr,decr,Nat.sub_add_cancel h]
  simp [incr,decr,e]
lemma decr_zero {α : Type} [DecidableEq α] {s : α → ℕ} {i : α} (h : s i = 0) :
    decr s i = s := by
  unfold decr; rw [show s i - 1 = s i by omega,Function.update_eq_self]
lemma dplus_bound (B : Bellman D) (i : Fin n) (s : State n) :
    |dplus B i s| ≤ B.R := by
  rw [dplus,abs_of_nonneg (sub_nonneg.mpr (B.lip s i).1)]
  linarith [(B.lip s i).2]
lemma dminus_bound (B : Bellman D) (i : Fin n) (s : State n) :
    |dminus B i s| ≤ B.R := by
  by_cases e : s i = 0
  · rw [dminus,decr_zero e,sub_self,abs_zero];exact B.nonneg
  have h := dplus_bound B i (decr s i)
  rwa [dplus,incr_decr (Nat.pos_of_ne_zero e),abs_sub_comm] at h
def shock (π : MatchingPolicy) (B : Bellman D) (T : ℝ) (ω : RandomSeeds) :=
  (∑ i, tally D T (fun k ω => kind D ω k = some i ∧ arr D ω k ≤ T)
    (fun k ω => dplus B i (pop D π (arr D ω k) ω)) ω)
  + ∑ i, tally D T (fun k ω => Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T)
    (fun k ω => dminus B i (pop D π (dep D ω k) ω)) ω
lemma gen_transfer (h : admissible D π) (B : Bellman D) (T : ℝ) :
    Transfer T (shock π B T) (fun p => gen D B.V (pop D π p.1 p.2)) := by
  apply Transfer.add
  · exact Transfer.sum fun i => transfer_birth T i ((pop_predict h (adapt h)).comp (dplus B i))
      ⟨B.R,fun t ω => dplus_bound B i _⟩
  apply Transfer.sum;intro i
  let Q := fun k t ω => Live D π i t ω k
  have hq (k) : Predict D false (fun t ω => if Q k t ω then (1:ℝ≥0∞) else 0) :=
    (Predict.const D false 1).live h (adapt h) i k
  refine (transfer_death (Q:=Q) T i ((pop_predict h (adapt h)).comp (dminus B i))
    ⟨B.R,fun t ω => dminus_bound B i _⟩ hq (fun _ _ _ ha => ⟨ha.1,ha.2.1,ha.2.2.1⟩)).congr
    EventuallyEq.rfl ?_
  have hn := Nat.zero_lt_of_lt i.isLt
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_ae D hn)] with p hp
  change Path D p.2 at hp
  change μ D i * (liveCount D π i p.1 p.2).toReal * _ = _
  rw [hp.live_count,hp.pop_eq,ENNReal.toReal_natCast];rfl
end
end DynCore
end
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
def history (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (T : ℝ) : Finset ℝ :=
  (born D T ω).image (arr D ω) ∪
    (((born D T ω).filter fun k => dep D ω k ≤ T).image (dep D ω)) ∪
    ((edges D π T ω).image fun e => (π e ω).toReal)
def action (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) : Prop :=
  ∃ e, π e ω = ENNReal.ofReal t
def livePool (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  (born D t ω).filter fun k =>
    arr D ω k < t ∧ t ≤ dep D ω k ∧ Fresh π ω t k
def nowPool (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  (born D t ω).filter fun k => present D ω t k ∧ Fresh π ω t k
def postPool (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  (born D t ω).filter fun k => t < dep D ω k ∧ unmatchedAt π ω k t
def role {α : Type} (p : ℕ → α → Prop) (s : Finset ℕ) (i : α) :=
  (s.filter fun k => p k i).card
def types (D : Instance n) (ω : RandomSeeds) (k : ℕ) (i : Fin n) :=
  kind D ω k = some i
lemma Path.livePool (h : Path D ω) (π : MatchingPolicy) (t : ℝ) (k : ℕ) :
    k ∈ livePool D π ω t ↔ arr D ω k < t ∧ t ≤ dep D ω k ∧ Fresh π ω t k :=
  Finset.mem_filter.trans (and_iff_right_of_imp fun e => h.mem_born.mpr e.1.le)
lemma Path.postPool (h : Path D ω) (π : MatchingPolicy) (t : ℝ) (k : ℕ) :
    k ∈ postPool D π ω t ↔ arr D ω k ≤ t ∧ t < dep D ω k ∧ unmatchedAt π ω k t :=
  Finset.mem_filter.trans (and_congr_left fun _ => h.mem_born)
lemma Path.nowPool (h : Path D ω) (π : MatchingPolicy) (t : ℝ) (k : ℕ) :
    k ∈ nowPool D π ω t ↔ present D ω t k ∧ Fresh π ω t k :=
  Finset.mem_filter.trans (and_iff_right_of_imp fun e => h.mem_born.mpr e.1.2.1)
lemma Path.pop_role (h : Path D ω) (π : MatchingPolicy) (t : ℝ) :
    pop D π t ω = role (types D ω) (DynCore.livePool D π ω t) := by
  funext i;rw [h.pop_eq]
  unfold role;congr 1
  ext k;rw [live_mem h,Finset.mem_filter,h.livePool]
  unfold Live types;tauto
lemma post_role (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    postNow D π ω t = role (types D ω) (postPool D π ω t) := by
  funext i;unfold postNow role;congr 1
  ext k; rw [Finset.mem_filter,Finset.mem_filter];unfold types postPool born;rw [Finset.mem_filter];tauto
lemma no_action_before (h : Path D ω) (hf : feasiblePath D π ω)
    {e : Edge} (he : π e ω ≠ ⊤) :
    0 < (π e ω).toReal :=
  (h.birth _).trans_le (hf.1 e he).2.1.2.1
lemma hist_mem (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    t ∈ history D π ω T ↔ 0 < t ∧ t ≤ T ∧ (event D ω t ∨ action π ω t) := by
  unfold history
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ((⟨k,hk,rfl⟩|⟨k,⟨_,hk⟩,rfl⟩)|⟨e,he,rfl⟩)
    · exact ⟨h.birth _,h.mem_born.mp hk,.inl (.inl ⟨k,rfl⟩)⟩
    · exact ⟨(h.birth k).trans_le (dep_ge D h.pos k),hk,.inl (.inr ⟨k,rfl⟩)⟩
    · exact ⟨no_action_before h hf (edge_finite he),
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((h.edges_iff hf hT e).mp he)).trans
          (ENNReal.toReal_ofReal hT).le,
        .inr ⟨e,(ENNReal.ofReal_toReal (edge_finite he)).symm⟩⟩
  rintro ⟨ht,hT',((⟨k,rfl⟩|⟨k,rfl⟩)|⟨e,he⟩)⟩
  · exact .inl (.inl ⟨k,h.mem_born.mpr hT',rfl⟩)
  · exact .inl (.inr ⟨k,⟨h.mem_born.mpr ((dep_ge D h.pos k).trans hT'),hT'⟩,rfl⟩)
  exact .inr ⟨e,(h.edges_iff hf hT _).mpr (he.le.trans (ENNReal.ofReal_le_ofReal hT')),
    by rw [he,ENNReal.toReal_ofReal ht.le]⟩
def poolAt (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (S : Finset ℝ) :=
  (S.filter fun _ => True).biUnion fun t =>
    (born D t ω).filter fun k =>
      arr D ω k = t ∧ dep D ω k ∉ S ∧
      ∀ e, e.1 = k ∨ e.2 = k → π e ω ≠ ⊤ → (π e ω).toReal ∉ S
lemma mem_pool (h : Path D ω) (π : MatchingPolicy) (S : Finset ℝ) (k : ℕ) :
    k ∈ poolAt D π ω S ↔ arr D ω k ∈ S ∧ dep D ω k ∉ S ∧
      ∀ e, e.1 = k ∨ e.2 = k → π e ω ≠ ⊤ → (π e ω).toReal ∉ S := by
  simp only [poolAt,Finset.mem_biUnion,Finset.mem_filter,and_true,h.mem_born]
  constructor
  · rintro ⟨_,h1,_,rfl,h2⟩;exact ⟨h1,h2⟩
  intro e;exact ⟨_,e.1,le_rfl,rfl,e.2⟩
lemma pool_post (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    poolAt D π ω (history D π ω T) = postPool D π ω T := by
  ext k
  have h1 : event D ω (arr D ω k) := .inl ⟨k,rfl⟩
  have h2 : event D ω (dep D ω k) := .inr ⟨k,rfl⟩
  rw [mem_pool h,h.postPool,hist_mem h hf hT,hist_mem h hf hT]
  simp only [h.birth,true_and,h1,h2,true_or,(h.birth k).trans_le (dep_ge D h.pos k),and_true,not_le]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro he e hk
    by_cases ha : π e ω = ⊤
    · exact .inl ha
    right
    by_contra! hlt
    exact he e hk ha ((hist_mem h hf hT).mpr ⟨no_action_before h hf ha,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt).trans (ENNReal.toReal_ofReal hT).le,
      .inr ⟨e,(ENNReal.ofReal_toReal ha).symm⟩⟩)
  intro he e hk ha hm
  have hh := ((hist_mem h hf hT).mp hm).2.1
  exact ((he e hk).resolve_left ha).not_ge ((ENNReal.ofReal_toReal ha).symm.le.trans
    (ENNReal.ofReal_le_ofReal hh))
lemma pool_live (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (ht : t ≤ T) :
    poolAt D π ω ((history D π ω T).filter (· < t)) = livePool D π ω t := by
  ext k
  rw [mem_pool h,h.livePool,Finset.mem_filter, Finset.mem_filter]
  have ha : arr D ω k < t → arr D ω k ∈ history D π ω T :=
    fun he => (hist_mem h hf hT).mpr ⟨h.birth _,he.le.trans ht,.inl (.inl ⟨k,rfl⟩)⟩
  have hb : dep D ω k < t → dep D ω k ∈ history D π ω T :=
    fun he => (hist_mem h hf hT).mpr ⟨(h.birth k).trans_le (dep_ge D h.pos k),
      he.le.trans ht,.inl (.inr ⟨k,rfl⟩)⟩
  rw [and_iff_right_of_imp ha,and_iff_right_of_imp hb,not_lt]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e f hk he
    have hm : π f ω ≠ ⊤ := (lt_of_lt_of_le he le_top).ne
    have hf' := (earlier_real hm).mp he
    exact e f hk hm (Finset.mem_filter.mpr ⟨(hist_mem h hf hT).mpr ⟨no_action_before h hf hm,
      hf'.le.trans ht,.inr ⟨f,(ENNReal.ofReal_toReal hm).symm⟩⟩,hf'⟩)
  intro he e hk ha hm
  exact he e hk ((earlier_real ha).mpr (Finset.mem_filter.mp hm).2)
lemma sum_telescope (S : Finset ℝ) (f : Finset ℝ → ℝ) :
    (∑ t ∈ S, (f (S.filter (· ≤ t)) - f (S.filter (· < t)))) = f S - f ∅ := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    have e1 : (insert a S).filter (· ≤ a) = insert a S := by
      ext k;simp;intro h;exact h.elim Eq.le fun h' => (ha _ h').le
    have e2 : (insert a S).filter (· < a) = S := by
      ext k;simp;constructor
      · rintro ⟨h,h'⟩;exact h.resolve_left h'.ne
      · exact fun h => ⟨.inr h,ha _ h⟩
    rw [Finset.sum_insert hn,e1,e2]
    refine Eq.trans (congrArg (fun x => f (insert a S) - f S + x) ?_) (show
      f (insert a S) - f S + (f S - f ∅) = _ by ring)
    refine Eq.trans (Finset.sum_congr rfl ?_) ih
    intro t ht
    simp [Finset.filter_insert,(ha t ht).not_ge,(ha t ht).not_gt]
lemma telescope (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T)
    (f : Finset ℕ → ℝ) :
    (∑ t ∈ history D π ω T, (f (postPool D π ω t) - f (livePool D π ω t))) =
      f (postPool D π ω T) - f ∅ := by
  have e (t : ℝ) (ht : t ∈ history D π ω T) :
      (history D π ω T).filter (· ≤ t) = history D π ω t := by
    obtain ⟨h1,h2,_⟩ := (hist_mem h hf hT).mp ht
    ext u;rw [Finset.mem_filter,hist_mem h hf hT,hist_mem h hf h1.le]
    exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.2⟩,fun e =>
      ⟨⟨e.1,e.2.1.trans h2,e.2.2⟩,e.2.1⟩⟩
  have ht := sum_telescope (history D π ω T) (fun S => f (poolAt D π ω S))
  rw [pool_post h hf hT,show poolAt D π ω ∅ = ∅ by simp [poolAt]] at ht
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro t hm
  obtain ⟨h1,h2,_⟩ := (hist_mem h hf hT).mp hm
  rw [e t hm,pool_post h hf h1.le,pool_live h hf hT h2]
lemma history_prev (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 < t) :
    livePool D π ω t = ∅ ∨
      ∃ s, 0 < s ∧ (event D ω s ∨ action π ω s) ∧ livePool D π ω t = postPool D π ω s := by
  let S := (history D π ω t).filter (· < t)
  rw [←pool_live h hf ht.le le_rfl]
  by_cases hs : S.Nonempty
  · let s := S.max' hs
    have hmem : s ∈ S := Finset.max'_mem S hs
    obtain ⟨h1,h2,h3⟩ := (hist_mem h hf ht.le).mp (Finset.mem_filter.mp hmem).1
    have e : S = history D π ω s := by
      ext u;constructor
      · intro hu;have hu' := (hist_mem h hf ht.le).mp (Finset.mem_filter.mp hu).1
        exact (hist_mem h hf h1.le).mpr ⟨hu'.1,Finset.le_max' _ _ hu,hu'.2.2⟩
      intro hu; obtain ⟨hu1,hu2,hu3⟩ := (hist_mem h hf h1.le).mp hu
      exact Finset.mem_filter.mpr ⟨(hist_mem h hf ht.le).mpr ⟨hu1,hu2.trans h2,hu3⟩,
        hu2.trans_lt (Finset.mem_filter.mp hmem).2⟩
    exact .inr ⟨s,h1,h3,(congrArg (poolAt D π ω) e).trans (pool_post h hf h1.le)⟩
  left;change poolAt D π ω S = ∅
  rw [Finset.not_nonempty_iff_eq_empty.mp hs];simp [poolAt]
lemma pool_miss (h : Path D ω) (π : MatchingPolicy) (k : ℕ) :
    k ∉ livePool D π ω (arr D ω k) := by simp [h.livePool]
lemma arrival_fresh (h : Path D ω) (hf : feasiblePath D π ω) (k : ℕ) :
    Fresh π ω (arr D ω k) k := by
  intro e he hl
  have hn := (lt_of_lt_of_le hl le_top).ne
  have hm := (hf.1 e hn).2
  have he' := (earlier_real hn).mp hl
  rcases he with rfl|rfl
  · exact he'.not_ge hm.1.2.1
  exact he'.not_ge hm.2.2.1
lemma arrival_present (h : Path D ω) (k : ℕ) :
    present D ω (arr D ω k) k := by
  obtain ⟨i,hi⟩ := h.typ k
  refine ⟨(h.birth k).le,le_rfl,i,hi,?_⟩
  rw [show departureTime _ _ _ = _ from dep_eq hi]
  cases e : D.lifetime i with
  | immediate => exact .inr ⟨rfl,rfl⟩
  | exponential r hr =>
    left;exact lt_add_of_pos_right _ (by simpa [μ,e,finiteDeathRate] using div_pos (h.pos (k,2)) hr)
lemma pool_unaffected (h : Path D ω) (π : MatchingPolicy) {k : ℕ} (ha : arr D ω k ≠ t)
    (hd : dep D ω k ≠ t) : k ∈ nowPool D π ω t ↔ k ∈ livePool D π ω t := by
  rw [h.nowPool,h.livePool]
  constructor
  · rintro ⟨⟨_,he,i,hi,h'⟩,hf⟩
    exact ⟨he.lt_of_ne ha,((h').resolve_right (fun hh => ha hh.2.symm)).le,hf⟩
  rintro ⟨he,h',hf⟩;obtain ⟨i,hi⟩ := h.typ k
  exact ⟨⟨(h.birth k).le.trans he.le,he.le,i,hi,.inl (h'.lt_of_ne hd.symm)⟩,hf⟩
lemma pool_birth (h : Path D ω) (hf : feasiblePath D π ω) (k : ℕ) :
    nowPool D π ω (arr D ω k) = insert k (livePool D π ω (arr D ω k)) := by
  ext m;rw [Finset.mem_insert]
  by_cases e : m=k
  · subst m;exact iff_of_true ((h.nowPool _ _ _).mpr
      ⟨arrival_present h k,arrival_fresh h hf k⟩) (.inl rfl)
  rw [or_iff_right e];exact pool_unaffected h π (h.strict.injective.ne e) (h.dep_arr m k e)
lemma pool_depart (h : Path D ω) (π : MatchingPolicy) {k : ℕ}
    (he : arr D ω k < dep D ω k) :
    nowPool D π ω (dep D ω k) = (livePool D π ω (dep D ω k)).erase k := by
  ext m;rw [Finset.mem_erase]
  by_cases e : m=k
  · subst m
    rw [h.nowPool];apply iff_of_false _ (fun hm => hm.1 rfl)
    rintro ⟨⟨_,_,i,hi,hp⟩,_⟩
    exact hp.elim (lt_irrefl _) (fun e => he.ne e.2.symm)
  rw [and_iff_right e]
  exact pool_unaffected h π (h.dep_arr k m (Ne.symm e)).symm (h.dep_dep m k e)
lemma pool_none (h : Path D ω) (π : MatchingPolicy) (he : ¬event D ω t) :
    nowPool D π ω t = livePool D π ω t := by
  ext k;exact pool_unaffected h π (fun ha => he (.inl ⟨k,ha⟩)) (fun hd => he (.inr ⟨k,hd⟩))
variable {α : Type} [DecidableEq α] {p : ℕ → α → Prop}
lemma role_insert {k : ℕ} {S : Finset ℕ} (hk : k ∉ S)
    {i : α} (hi : ∀ j, p k j ↔ j=i) : role p (insert k S) = incr (role p S) i := by
  funext j
  by_cases e : j=i
  · subst j;simp [role,incr,Finset.filter_insert,hi,hk]
  simp [role,incr,Finset.filter_insert,hi,e]
lemma role_erase {k : ℕ} {S : Finset ℕ} (hk : k ∈ S)
    {i : α} (hi : ∀ j, p k j ↔ j=i) : role p (S.erase k) = decr (role p S) i := by
  have he := role_insert (Finset.notMem_erase k S) hi
  rw [Finset.insert_erase hk] at he
  rw [he];simp [decr,incr,Function.update_idem]
def pulse (D : Instance n) (ω : RandomSeeds) (T : ℝ) (K : ℕ → ℝ) (Y : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ born D T ω, if K k = t then Y k else 0
lemma pulse_none (D : Instance n) (ω : RandomSeeds) {K : ℕ → ℝ} (Y : ℕ → ℝ) (T : ℝ)
    (he : ¬∃ k, K k = t) : pulse D ω T K Y t = 0 := by
  exact Finset.sum_eq_zero fun k _ => if_neg fun h => he ⟨k,h⟩
lemma pulse_one {K : ℕ → ℝ} (hk : Function.Injective K) (Y : ℕ → ℝ)
    {k : ℕ} (hb : k ∈ born D T ω) : pulse D ω T K Y (K k) = Y k := by
  unfold pulse;rw [Finset.sum_eq_single_of_mem k hb,if_pos rfl]
  intro m _ hm;exact if_neg (hk.ne hm)
lemma pulse_dep (h : Path D ω) (Y : ℕ → ℝ) {k : ℕ} (hk : dep D ω k ≤ T) :
    pulse D ω T (dep D ω) Y (dep D ω k) = Y k :=
  pulse_one (fun j m he => by_contra fun e => h.dep_dep j m e he) Y
    (h.mem_born.mpr ((dep_ge D h.pos k).trans hk))
lemma pulse_sum (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T)
    (K : ℕ → ℝ) (hk : ∀ k, 0 < K k ∧ event D ω (K k)) (Y : ℕ → ℝ) :
    (∑ t ∈ history D π ω T, pulse D ω T K Y t) =
    ∑ k ∈ born D T ω, if K k ≤ T then Y k else 0 := by
  unfold pulse;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  have e : K k ∈ history D π ω T ↔ K k ≤ T := by
    rw [hist_mem h hf hT];simp [(hk k).1,(hk k).2]
  simp [e]
lemma act_iff (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (e : Edge) :
    e ∈ actNow D π ω t ↔ π e ω = ENNReal.ofReal t := by
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun he =>
    (Finset.mem_filter.mp ((h.edges_iff hf ht e).mpr he.le)).1)
lemma paid_split (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) :
    paid D π T ω = ∑ t ∈ history D π ω T, ∑ e ∈ actNow D π ω t, pairReward D ω e := by
  have e (t) (ht : t ∈ history D π ω T) :
      actNow D π ω t = (edges D π T ω).filter (fun e => (π e ω).toReal = t) := by
    obtain ⟨h1,h2,_⟩ := (hist_mem h hf hT).mp ht
    ext e;rw [act_iff h hf h1.le,Finset.mem_filter]
    exact ⟨fun he => ⟨(h.edges_iff hf hT e).mpr (he.le.trans (ENNReal.ofReal_le_ofReal h2)),
        by rw [he,ENNReal.toReal_ofReal h1.le]⟩,fun he =>
          he.2 ▸ (ENNReal.ofReal_toReal (edge_finite he.1)).symm⟩
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun t ht => congrArg (fun S =>
    ∑ e ∈ S, pairReward D ω e) (e t ht))).symm
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  simp [show (π e ω).toReal ∈ history D π ω T by
    unfold history;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)]
end
end DynCore
end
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
lemma available_eq (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    (availableBefore D π ω t).toFinset = nowPool D π ω t := by
  ext k;simp [availableBefore,nowPool,born,Fresh,Earlier]
lemma counts_list (K : ℕ → Option (Fin n)) (l : List ℕ) (hl : l.Nodup) (i : Fin n) :
    (l.filterMap K).count i = Fire.counts K l.toFinset i := by
  induction l with
  | nil => simp [Fire.counts]
  | cons k l ih =>
    obtain ⟨hk,hl'⟩ := List.nodup_cons.mp hl
    specialize ih hl'
    unfold Fire.counts at *
    cases e : K k with
    | none => simp [List.filterMap_cons,e,Finset.filter_insert,ih]
    | some j =>
      by_cases eq : j=i
      · subst i;simp [List.filterMap_cons,e,Finset.filter_insert,ih,hk]
      simp [List.filterMap_cons,e,Finset.filter_insert,ih,eq]
lemma pre_eq (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    preNow D π ω t = Fire.counts (kind D ω) (availableBefore D π ω t).toFinset :=
  funext fun i => counts_list _ _ (List.nodup_range.filter _) i
lemma pre_role (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    preNow D π ω t = role (types D ω) (nowPool D π ω t) := by
  rw [pre_eq,available_eq];funext i;unfold role Fire.counts;congr 1
  ext k;rw [Finset.mem_filter,Finset.mem_filter];rfl
lemma plays {A : Finset ℕ} (h : Path D ω) {E : Fire.Pairs}
    (hv : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2)
    (hd : ∀ e ∈ E, ∀ f ∈ E, sharesAgent e f → e=f) :
    ∃ b, Fire.Play D (kind D ω) A E b := by
  induction E using Finset.induction_on generalizing A with
  | empty =>
    exact ⟨0,by constructor <;> simp [Fire.left,show Fire.free ∅ = fun _ => True by ext;simp [Fire.free]]⟩
  | @insert e E he ih =>
    rcases e with ⟨u,v⟩
    obtain ⟨hu,hv',hlt⟩ := hv (u,v) (Finset.mem_insert_self _ _)
    obtain ⟨i,hi⟩ := h.typ u
    obtain ⟨j,hj⟩ := h.typ v
    have ht : v ∈ A.erase u := Finset.mem_erase.mpr ⟨hlt.ne',hv'⟩
    have hb : ∀ e ∈ E, e.1 ∈ (A.erase u).erase v ∧ e.2 ∈ (A.erase u).erase v ∧ e.1 < e.2 := by
      intro e he'
      have hvalid := hv e (Finset.mem_insert_of_mem he')
      have hn : ¬ sharesAgent e (u,v) := fun sh =>
        he ((hd e (Finset.mem_insert_of_mem he') _ (Finset.mem_insert_self _ _) sh) ▸ he')
      simp only [sharesAgent] at hn
      simp only [Finset.mem_erase];tauto
    obtain ⟨c,hc⟩ := ih hb (fun a ha b hb => hd a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb))
    refine ⟨_,Fire.extend hu hv' hlt (Or.inl ⟨hi,hj⟩) ?_ hc⟩
    ext k;rw [Pi.add_apply,DP.single_deg]
    have h1 := Fire.counts_erase hu hi k
    have h2 := Fire.counts_erase ht hj k
    rw [add_comm (if i=k then 1 else 0),←add_assoc,h2];exact h1
lemma bell_action (h : Path D ω) (hf : feasiblePath D π ω) (ht : 0 ≤ t) (B : Bellman D) :
    (∑ e ∈ actNow D π ω t, pairReward D ω e) + B.V (postNow D π ω t) ≤
      B.V (preNow D π ω t) := by
  have hm (e) (he : e ∈ actNow D π ω t) := (act_iff h hf ht e).mp he
  have hn (e) (he : e ∈ actNow D π ω t) : π e ω ≠ ⊤ := (hm _ he).trans_ne ENNReal.ofReal_ne_top
  have hd (e) (he : e ∈ actNow D π ω t) (f) (hf' : f ∈ actNow D π ω t) :=
    hf.2 e f (hn _ he) (hn _ hf')
  let A := (availableBefore D π ω t).toFinset
  have hv (e) (he : e ∈ actNow D π ω t) : e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2 := by
    obtain ⟨he',h1,h2⟩ := hf.1 e (hn _ he)
    rw [hm e he,ENNReal.toReal_ofReal ht] at h1 h2
    have hfr (k : ℕ) (hk : e.1=k ∨ e.2=k) : Fresh π ω t k := by
      intro f hfk ha
      have hm' := (lt_of_lt_of_le ha le_top).ne
      have eq := hf.2 f e hm' (hn _ he) (by unfold sharesAgent;grind)
      subst f
      exact ha.ne (hm _ he)
    unfold A;rw [available_eq,h.nowPool,h.nowPool]
    exact ⟨⟨h1,hfr _ (.inl rfl)⟩,⟨h2,hfr _ (.inr rfl)⟩,he'⟩
  obtain ⟨b,hb⟩ := plays h hv hd
  rw [pre_eq,Fire.post_eq h hf ht]
  have he := hb.rest
  have hl : deg b ≤ Fire.counts (kind D ω) A := by
    rw [←he];exact fun i => Nat.le_add_left _ _
  have e : Fire.counts (kind D ω) A - deg b = Fire.counts (kind D ω) (Fire.left A (actNow D π ω t)) := by
    rw [←he];ext i;simp
  have ha := B.act _ _ hl
  rw [residual,e,←hb.pay] at ha
  exact ha
def bShock (π : MatchingPolicy) (B : Bellman D) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if kind D ω k = some i then dplus B i (pop D π (arr D ω k) ω) else 0
def dShock (π : MatchingPolicy) (B : Bellman D) (ω : RandomSeeds) (i : Fin n) (k : ℕ) :=
  if Live D π i (dep D ω k) ω k then dminus B i (pop D π (dep D ω k) ω) else 0
lemma pulse_change (h : Path D ω) (hf : feasiblePath D π ω) (ht : t ≤ T) (B : Bellman D) :
    (∑ i, pulse D ω T (arr D ω) (bShock π B ω i) t) +
      (∑ i, pulse D ω T (dep D ω) (dShock π B ω i) t) =
    B.V (preNow D π ω t) - B.V (pop D π t ω) := by
  rw [pre_role]
  by_cases ha : ∃ k, arr D ω k = t
  · obtain ⟨k,rfl⟩ := ha
    obtain ⟨i,hi⟩ := h.typ k
    have hb : ∀ j, pulse D ω T (arr D ω) (bShock π B ω j) (arr D ω k) = bShock π B ω j k :=
      fun _ => pulse_one h.strict.injective _ (h.mem_born.mpr ht)
    have hd (j) : pulse D ω T (dep D ω) (dShock π B ω j) (arr D ω k) = 0 := by
      by_cases e : ∃ m, dep D ω m = arr D ω k
      · obtain ⟨m,hm⟩ := e
        have eq : m=k := by_contra fun h' => h.dep_arr _ _ h' hm
        subst m
        rw [←hm,pulse_dep h _ (hm.le.trans ht)]
        simp [dShock,Live,hm]
      exact pulse_none _ _ _ _ e
    rw [pool_birth h hf,role_insert (pool_miss h π k)
      (i:=i) (fun j => by simp [types,hi,eq_comm])]
    simp [hb,hd,bShock,hi,dplus,h.pop_role]
  simp only [fun i => pulse_none D ω (bShock π B ω i) T ha,Finset.sum_const_zero,zero_add]
  by_cases hd : ∃ k, dep D ω k = t
  · obtain ⟨k,rfl⟩ := hd
    obtain ⟨i,hi⟩ := h.typ k
    have hb (j) := pulse_dep h (dShock π B ω j) ht
    have hk : arr D ω k < dep D ω k :=
      (dep_ge D h.pos k).lt_of_ne (fun e => ha ⟨k,e⟩)
    rw [pool_depart h π hk]
    by_cases hl : k ∈ livePool D π ω (dep D ω k)
    · have hf' := ((h.livePool _ _ _).mp hl).2.2
      rw [role_erase hl (i:=i) (fun j => by simp [types,hi,eq_comm])]
      simp [hb,dShock,Live,hi,hk,hf',dminus,h.pop_role]
    · have hf' : ¬Fresh π ω (dep D ω k) k := by simpa [h.livePool,hk] using hl
      simp [hb,dShock,Live,hf',Finset.erase_eq_of_notMem hl,h.pop_role]
  have he : ¬event D ω t := not_or.mpr ⟨ha,hd⟩
  simp [fun i => pulse_none D ω (dShock π B ω i) T hd,pool_none h π he,h.pop_role]
lemma shock_eq (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (B : Bellman D) :
    shock π B T ω = ∑ t ∈ history D π ω T, (B.V (preNow D π ω t) - B.V (pop D π t ω)) := by
  have hs (t) (ht : t ∈ history D π ω T) :=
    pulse_change h hf ((hist_mem h hf hT).mp ht).2.1 B
  refine Eq.trans ?_ (Finset.sum_congr rfl hs)
  rw [Finset.sum_add_distrib,Finset.sum_comm,
      Finset.sum_comm (s:=history D π ω T)]
  unfold shock
  congr 1
  · apply Finset.sum_congr rfl;intro i _
    rw [pulse_sum h hf hT _ (fun k => ⟨h.birth k,.inl ⟨k,rfl⟩⟩)]
    unfold tally
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bShock;split_ifs <;> first | rfl | tauto
  apply Finset.sum_congr rfl;intro i _
  rw [pulse_sum h hf hT _ (fun k => ⟨(h.birth k).trans_le (dep_ge D h.pos k),.inr ⟨k,rfl⟩⟩)]
  unfold tally
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dShock;split_ifs <;> first | rfl | tauto
lemma shock_balance (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (B : Bellman D) :
    paid D π T ω + B.V (postNow D π ω T) - shock π B T ω =
      ∑ t ∈ history D π ω T, ((∑ e ∈ actNow D π ω t, pairReward D ω e)
        + B.V (postNow D π ω t) - B.V (preNow D π ω t)) := by
  have he := telescope h hf hT (fun S => B.V (role (types D ω) S))
  simp only [←post_role,← h.pop_role,show role (types D ω) ∅ = 0 by ext;simp [role],
    B.zero,sub_zero] at he
  rw [paid_split h hf hT,shock_eq h hf hT,←he,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma bellman_lip (B : Bellman D) (s : State n) :
    0 ≤ B.V s ∧ B.V s ≤ ∑ i, B.R * (s i : ℝ) := by
  induction s using WellFounded.induction (measure fun s : State n => ∑ i, s i).wf with
  | h s ih =>
    by_cases e : ∃ i, 0 < s i
    · obtain ⟨i,hi⟩ := e
      have he : (∑ j, s j) = (∑ j, decr s i j) + 1 := by
        have he' : (∑ j : Fin n, if j=i then (1:ℕ) else 0) = 1 := by simp
        rw [←he',←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro j _
        by_cases e : j=i
        · subst j;simp [decr,Nat.sub_add_cancel hi]
        simp [decr,e]
      obtain ⟨ha,hb⟩ := ih (decr s i) (show (∑ j, decr s i j) < ∑ j, s j by omega)
      have h := B.lip (decr s i) i
      rw [incr_decr hi] at h
      refine ⟨ha.trans h.1,h.2.trans ((add_le_add_left hb _).trans ?_)⟩
      simp only [←Finset.mul_sum,←Nat.cast_sum,he,Nat.cast_add,Nat.cast_one,mul_add,mul_one,le_refl]
    have eq : s = 0 := by ext i;exact Nat.eq_zero_of_le_zero (not_lt.mp fun hi => e ⟨i,hi⟩)
    simp [eq,B.zero]
lemma paid_le_shock (h : Path D ω) (hf : feasiblePath D π ω) (hT : 0 ≤ T) (B : Bellman D) :
    paid D π T ω ≤ shock π B T ω := by
  have hs := shock_balance h hf hT B
  have hn : paid D π T ω + B.V (postNow D π ω T) - shock π B T ω ≤ 0 := by
    rw [hs];exact Finset.sum_nonpos fun t ht =>
      sub_nonpos.mpr (bell_action h hf ((hist_mem h hf hT).mp ht).1.le B)
  linarith [(bellman_lip B (postNow D π ω T)).1]
lemma pop_normal (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :
    normal D (pop D π t ω) = pop D π t ω := by
  ext i
  unfold normal
  split
  · rename_i hi; simp [pop,immediate_live hi]
  rfl
lemma span_const (c : ℝ) (hT : 0 ≤ T) :
    (∫ _ : Point, c ∂span T) = c * T := by
  simp [integral_const, Measure.real,span_total,ENNReal.toReal_ofReal hT,mul_comm]
lemma step_reward (hn : 0 < n) (h : admissible D π) (hT : 0 < T) :
    ((T⁻¹ : ℝ) : EReal) * expectedReward D π T =
      (((∫ ω, paid D π T ω ∂seedLaw) / T : ℝ) : EReal) := by
  rw [reward_paid hn h hT.le,←EReal.coe_mul,div_eq_mul_inv,mul_comm]
theorem bellman_upper (B : Bellman D) (hn : 0 < n) (h : admissible D π) :
    averageReward D π ≤ (B.g : EReal) := by
  refine liminf_le_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have r := gen_transfer h B T
  rw [step_reward hn h hT,EReal.coe_le_coe_iff,div_le_iff₀ hT]
  refine le_trans (integral_mono_ae (integr_paid hn h hT.le) r.lhs ?_) ?_
  · filter_upwards [path_ae D hn,h.2.2] with ω hw hf using paid_le_shock hw hf hT.le B
  rw [r.eq,←span_const B.g hT.le]
  exact integral_mono r.rhs (integrable_const _) (fun p => B.wait _ (pop_normal _ _ _ _))
def ExactPath (D : Instance n) (π : MatchingPolicy) (B : Bellman D) (ω : RandomSeeds) :=
  Path D ω ∧ feasiblePath D π ω ∧ (∀ t, 0 ≤ t → action π ω t → event D ω t) ∧
    ∀ t, event D ω t →
    (∑ e ∈ actNow D π ω t, pairReward D ω e) + B.V (postNow D π ω t) = B.V (preNow D π ω t) ∧
      gen D B.V (postNow D π ω t) = B.g
lemma exact_ae (hn : 0 < n) (h : admissible D π) (hs : stationary D π) {B : Bellman D}
    (hb : follows D π B) : ∀ᵐ ω ∂seedLaw, ExactPath D π B ω := by
  filter_upwards [path_ae D hn,h.2.2,hs.2,hb] with ω hw hf hs' hb'
  refine ⟨hw,hf,?_,hb'⟩
  rintro t ht ⟨e,he⟩
  have hm := hs' e (he.trans_ne ENNReal.ofReal_ne_top)
  rw [he] at hm
  rcases hm with ⟨k,hk⟩ | ⟨k,hk⟩
  · left; exact ⟨k,(ENNReal.ofReal_eq_ofReal_iff (hw.birth k).le ht).mp hk⟩
  right; exact ⟨k,(ENNReal.ofReal_eq_ofReal_iff
    ((hw.birth k).le.trans (dep_ge D hw.pos k)) ht).mp hk⟩
lemma exact_gen {B : Bellman D} (h : ExactPath D π B ω) (ht : 0 < t) :
    gen D B.V (pop D π t ω) = B.g := by
  rw [h.1.pop_role]
  rcases history_prev h.1 h.2.1 ht with e|⟨s,hs,hs',e⟩
  · rw [e,show role (types D ω) ∅ = 0 by ext;simp [role]];exact B.init
  rw [e,←post_role]
  exact (h.2.2.2 s (hs'.elim id (h.2.2.1 s hs.le))).2
lemma exact_shock {B : Bellman D} (h : ExactPath D π B ω) (ht : 0 ≤ T) :
    paid D π T ω + B.V (postNow D π ω T) = shock π B T ω := by
  rw [← sub_eq_zero,shock_balance h.1 h.2.1 ht B]
  apply Finset.sum_eq_zero;intro t hm
  obtain ⟨ha,_,hb⟩ := (hist_mem h.1 h.2.1 ht).mp hm
  exact sub_eq_zero.mpr (h.2.2.2 t (hb.elim id (h.2.2.1 t ha.le))).1
lemma post_le_survival (h : Path D ω) (π : MatchingPolicy) (T : ℝ) (i : Fin n) :
    (postNow D π ω T i : ℝ) ≤ (survival D i T ω).toReal := by
  unfold survival
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk =>
    if_neg (fun (e : kind D ω k = some i ∧ arr D ω k ≤ T ∧ T < dep D ω k) =>
      hk (h.mem_born.mpr e.2.1))),←Finset.sum_filter,Finset.sum_const,nsmul_one,ENNReal.toReal_natCast]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro k hk
  obtain ⟨ha,hb,hc,_⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨ha,hb,h.mem_born.mp ha,hc⟩
lemma lower_avg (hn : 0 < n) (h : admissible D π) {g c : ℝ}
    (he : ∀ T, 0 < T → g*T ≤ (∫ ω, paid D π T ω ∂seedLaw) + c) :
    (g : EReal) ≤ averageReward D π := by
  have ht : Tendsto (fun t : ℝ => g - c/t) atTop (nhds g) := by
    simpa using (tendsto_const_nhds (x:=g)).sub
      ((tendsto_const_nhds (x:=c)).div_atTop (tendsto_id (α:=ℝ)))
  have he' := EReal.tendsto_coe.mpr ht
  refine le_trans (le_of_eq he'.liminf_eq.symm) (liminf_le_liminf ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [step_reward hn h hT]
  change ((g - c/T : ℝ) : EReal) ≤ _
  rw [EReal.coe_le_coe_iff,le_div_iff₀ hT,sub_mul,div_mul_cancel₀ _ hT.ne',sub_le_iff_le_add]
  exact he T hT
lemma expected_survival_bound (D : Instance n) (i : Fin n) (T : ℝ) :
    Integrable (fun ω => (survival D i T ω).toReal) seedLaw ∧
    (∫ ω, (survival D i T ω).toReal ∂seedLaw) ≤ D.arrivalRate i * (1 / μ D i) := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (surv_bound D i T)
  have hm := survival_meas D i T
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top (surv_bound D i T)) ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (D.positive i).le (one_div_nonneg.mpr (μ_nonneg D i)))]
theorem bellman_lower (hn : 0 < n) (h : admissible D π) (hs : stationary D π) {B : Bellman D}
    (hb : follows D π B) : (B.g : EReal) ≤ averageReward D π := by
  apply lower_avg hn h (c:=∑ i, B.R * (D.arrivalRate i * (1 / μ D i)))
  intro T hT
  have r := gen_transfer h B T
  have hw := exact_ae hn h hs hb
  have he : (∫ p, gen D B.V (pop D π p.1 p.2) ∂span T) = B.g * T := by
    rw [←span_const B.g hT.le]
    apply integral_congr_ae
    have hT' : ∀ᵐ p : Point ∂span T, 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
        (fun _ h => h.1))
    filter_upwards [hT', Measure.quasiMeasurePreserving_snd.ae hw] with p hp hω using exact_gen hω hp
  rw [←he,←r.eq]
  have hm (i) := ((expected_survival_bound D i T).1).const_mul B.R
  refine le_trans (integral_mono_ae r.lhs ((integr_paid hn h hT.le).add
    (integrable_finsetSum Finset.univ (fun i _ => hm i))) ?_) ?_
  · filter_upwards [hw] with ω hω
    rw [←exact_shock hω hT.le]
    exact add_le_add le_rfl ((bellman_lip B _).2.trans
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (post_le_survival hω.1 π T i) B.nonneg))
  simp only [Pi.add_apply]
  rw [integral_add (integr_paid hn h hT.le) (integrable_finsetSum _ (fun i _ => hm i)),
    integral_finsetSum _ (fun i _ => hm i)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (expected_survival_bound D i T).2 B.nonneg
theorem optimal_of_follows (hn : 0 < n) (h : admissible D π) (hs : stationary D π)
    {B : Bellman D} (hb : follows D π B) : averageReward D π = optimalReward D := by
  refine le_antisymm (le_iSup (fun q : {q : MatchingPolicy // admissible D q} =>
      averageReward D q.val) ⟨π,h⟩) ?_
  exact (iSup_le (fun q : {q : MatchingPolicy // admissible D q} =>
    bellman_upper B hn q.property)).trans (bellman_lower hn h hs hb)
end
end DynCore
end


