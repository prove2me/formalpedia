-- Prove2me | solution 1 for ObliviousAdaptive172.Parallel.fixed_output_adaptive_transfer
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:21:20.382494+00:00
-- url     : https://prove2.me/submissions/e02d1561-9b13-4987-8a0d-db07f079d660

import Mathlib
import Definitions.hex_cd.hex_8c.Def_ObliviousAdaptive172_Parallel_PrivateTapeExecution
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ObliviousAdaptive172.Parallel

open MeasureTheory

section aux
variable {U W R Q : Type}

lemma perform_inv (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U)
    (s : Snapshot Q W) :
    (perform A r i s).config = none → (perform A r i s).work = ⊤ := by
  intro h
  unfold perform at *
  rcases hc : s.config with _ | q
  · simp
  · simp only [hc] at h ⊢
    rcases hr : runToReturn A r i q with _ | z
    · simp
    · simp [hr] at h

lemma perform_work_le (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U)
    (s : Snapshot Q W) : s.work ≤ (perform A r i s).work := by
  unfold perform
  rcases hc : s.config with _ | q
  · simp
  · simp only
    rcases hr : runToReturn A r i q with _ | z
    · simp
    · simp

lemma machineRun_inv (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) :
    (machineRun A r h).config = none → (machineRun A r h).work = ⊤ := by
  unfold machineRun
  have h0 : ∀ s : Snapshot Q W, (s.config = none → s.work = ⊤) →
      ∀ l : List U, ((l.foldl (fun s u => perform A r (some u) s) s).config = none →
        (l.foldl (fun s u => perform A r (some u) s) s).work = ⊤) := by
    intro s hs l
    induction l generalizing s with
    | nil => exact hs
    | cons u l ih => exact ih _ (perform_inv A r _ s)
  exact h0 _ (perform_inv A r _ _) h

lemma machineRun_work_le_append (A : PrivateTapeExecution U W R Q) (r : R) (h e : List U) :
    (machineRun A r h).work ≤ (machineRun A r (h ++ e)).work := by
  unfold machineRun
  rw [List.foldl_append]
  generalize (List.foldl (fun s u => perform A r (some u) s)
    (perform A r none ⟨some ⟨A.boot, fun _ => none⟩, none, 0⟩) h) = s
  induction e generalizing s with
  | nil => exact le_rfl
  | cons u e ih => exact (perform_work_le A r _ s).trans (ih _)

lemma machineRun_take_work_le (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) (t : ℕ) :
    (machineRun A r (h.take t)).work ≤ (machineRun A r h).work := by
  conv_rhs => rw [← List.take_append_drop t h]
  exact machineRun_work_le_append A r _ _

lemma observation_eq_of_work (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) (T : ℕ)
    (hw : (machineRun A r h).work ≤ T) :
    (machineRun A r h).observation = some (machineRun A r h).answer := by
  have : (machineRun A r h).config.isSome = true := by
    by_contra hc
    have hn : (machineRun A r h).config = none := by
      simpa using hc
    have := machineRun_inv A r h hn
    rw [this] at hw
    exact absurd hw (by simp)
  simp [Snapshot.observation, this]

/-! legality -/

lemma legal_nil (M : HistoryModel U) : M.Legal [] := by
  intro i hi; simp at hi

lemma legal_of_append (M : HistoryModel U) {h e : List U} (hl : M.Legal (h ++ e)) : M.Legal h := by
  intro i hi
  have := hl i (by simp; omega)
  simpa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using this

lemma legal_take (M : HistoryModel U) {h : List U} (hl : M.Legal h) (t : ℕ) :
    M.Legal (h.take t) := by
  apply legal_of_append M (e := h.drop t)
  simpa using hl

lemma legal_append_single (M : HistoryModel U) {h : List U} {u : U} (hl : M.Legal h)
    (hp : M.permitted h u) : M.Legal (h ++ [u]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · have := hl i hlt
    simpa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using this
  · subst heq
    simpa using hp

/-! interact -/

variable {Ξ : Type}

lemma interact_inv (observe : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) : (interact observe π η k).history.length ≤ k ∧
      (¬ (interact observe π η k).stopped → (interact observe π η k).history.length = k) := by
  induction k with
  | zero =>
    simp only [interact]
    rcases observe [] with _ | o <;> simp
  | succ k ih =>
    simp only [interact]
    by_cases hs : (interact observe π η k).stopped
    · simp [hs]; omega
    · have hl := ih.2 hs
      simp only [hs, Bool.false_eq_true, if_false]
      rcases π η (interact observe π η k).history (interact observe π η k).observations with _ | u
      · simp; omega
      · simp only
        rcases observe ((interact observe π η k).history ++ [u]) with _ | o <;> simp <;> omega

lemma interact_step (observe : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) : (interact observe π η (k+1)).history = (interact observe π η k).history ∨
      ∃ u, ¬ (interact observe π η k).stopped ∧
        π η (interact observe π η k).history (interact observe π η k).observations = some u ∧
        (interact observe π η (k+1)).history = (interact observe π η k).history ++ [u] := by
  simp only [interact]
  by_cases hs : (interact observe π η k).stopped
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, if_false]
    rcases hp : π η (interact observe π η k).history (interact observe π η k).observations
      with _ | u
    · left; simp
    · right
      refine ⟨u, by simp, rfl, ?_⟩
      simp only
      rcases observe ((interact observe π η k).history ++ [u]) with _ | o <;> simp

lemma interact_prefix (observe : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) : ∀ j ≤ k, (interact observe π η j).history =
      (interact observe π η k).history.take j := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [interact]
    rcases observe [] with _ | o <;> simp
  | succ k ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | heq
    · have hjk : j ≤ k := by omega
      rcases interact_step observe π η k with h | ⟨u, hs, _, h⟩
      · rw [h]; exact ih j hjk
      · rw [h, List.take_append_of_le_length]
        · exact ih j hjk
        · rw [(interact_inv observe π η k).2 hs]; exact hjk
    · subst heq
      rw [List.take_of_length_le]
      exact (interact_inv observe π η _).1

lemma interact_legal (M : HistoryModel U) (observe : List U → Option (Option W))
    (π : OutputPolicy U W Ξ) (hπ : AdmissiblePolicy M π) (η : Ξ) (k : ℕ) :
    M.Legal (interact observe π η k).history := by
  induction k with
  | zero =>
    simp only [interact]
    rcases observe [] with _ | o <;> simpa using legal_nil M
  | succ k ih =>
    rcases interact_step observe π η k with h | ⟨u, hs, hu, h⟩
    · rw [h]; exact ih
    · rw [h]; exact legal_append_single M ih (hπ _ _ _ _ ih hu)

lemma interact_hist_succ (o1 o2 : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) (h : interact o1 π η k = interact o2 π η k) :
    (interact o1 π η (k+1)).history = (interact o2 π η (k+1)).history := by
  simp only [interact]
  rw [h]
  by_cases hs : (interact o2 π η k).stopped
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, if_false]
    rcases π η (interact o2 π η k).history (interact o2 π η k).observations with _ | u
    · simp
    · simp only
      rcases o1 ((interact o2 π η k).history ++ [u]) with _ | a <;>
      rcases o2 ((interact o2 π η k).history ++ [u]) with _ | b <;> simp

lemma interact_agree (o1 o2 : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (K : ℕ) (hyp : ∀ j ≤ K, o1 (interact o2 π η j).history = o2 (interact o2 π η j).history) :
    interact o1 π η K = interact o2 π η K := by
  induction K with
  | zero =>
    have := hyp 0 le_rfl
    simp only [interact] at this ⊢
    rcases h2 : o2 [] with _ | b <;> simp [h2] at this ⊢ <;> simp [this]
  | succ K ih =>
    have ih' := ih (fun j hj => hyp j (by omega))
    have hK := hyp (K+1) le_rfl
    simp only [interact]
    rw [ih']
    by_cases hs : (interact o2 π η K).stopped
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, if_false]
      rcases hp : π η (interact o2 π η K).history (interact o2 π η K).observations with _ | u
      · simp
      · simp only
        have hh : (interact o2 π η (K+1)).history = (interact o2 π η K).history ++ [u] := by
          simp only [interact]
          simp only [hs, Bool.false_eq_true, if_false, hp]
          rcases o2 ((interact o2 π η K).history ++ [u]) with _ | b <;> simp
        rw [hh] at hK
        rw [hK]


lemma firstHit_eq_some_iff (P : List U → Prop) (h : List U) (t : ℕ) :
    firstHit P h = some t ↔ t ≤ h.length ∧ P (h.take t) ∧ ∀ s < t, ¬ P (h.take s) := by
  classical
  unfold firstHit
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, i, hi, hit, hlt⟩
    simp only [List.getElem_range, List.length_range] at hit hlt hi
    subst hit
    refine ⟨by omega, by simpa using hp, ?_⟩
    intro s hs
    have := hlt s hs
    simpa using this
  · rintro ⟨hl, hp, hlt⟩
    refine ⟨by simpa using hp, t, by simp; omega, by simp, ?_⟩
    intro j hj
    simpa using hlt j (by simpa using hj)

lemma firstHit_eq_none_iff (P : List U → Prop) (h : List U) :
    firstHit P h = none ↔ ∀ s ≤ h.length, ¬ P (h.take s) := by
  classical
  unfold firstHit
  rw [List.find?_eq_none]
  simp [Nat.lt_succ_iff]

lemma imp_meas {Ω : Type} [MeasurableSpace Ω] {p q : Ω → Prop}
    (hp : MeasurableSet {z | p z}) (hq : MeasurableSet {z | q z}) :
    MeasurableSet {z | p z → q z} := by
  have : {z | p z → q z} = {z | p z}ᶜ ∪ {z | q z} := by
    ext z; simp [imp_iff_not_or]
  rw [this]; exact hp.compl.union hq

lemma meas_good {Ω : Type} [MeasurableSpace Ω] (history : Ω → List U)
    (answer : Ω → List U → Option W) (cost : Ω → List U → ℕ∞) (P : List U → Prop)
    (ready : Ω → List U → Prop) (T : ℕ)
    (hm : (∀ k : ℕ, MeasurableSet {z | (history z).length = k}) ∧
  (∀ t : ℕ, MeasurableSet {z | P ((history z).take t)}) ∧
  (∀ t : ℕ, MeasurableSet {z | answer z ((history z).take t) = none}) ∧
  (∀ t k : ℕ, MeasurableSet {z | cost z ((history z).take t) ≤ k}) ∧
  (∀ t : ℕ, MeasurableSet {z | ready z ((history z).take t)})) :
    MeasurableSet {z | cost z ((history z).take ((firstHit P (history z)).getD (history z).length))
        ≤ T ∧
      (∀ t ≤ (history z).length, ¬ P ((history z).take t) → answer z ((history z).take t) = none) ∧
      (∀ t, firstHit P (history z) = some t → ready z ((history z).take t))} := by
  obtain ⟨hlen, hP, hans, hcost, hready⟩ := hm
  have hle : ∀ t : ℕ, MeasurableSet {z | t ≤ (history z).length} := by
    intro t
    have : {z | t ≤ (history z).length} = ⋃ k ∈ {k : ℕ | t ≤ k}, {z | (history z).length = k} := by
      ext z; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) (fun k _ => hlen k)
  have hsome : ∀ t : ℕ, MeasurableSet {z | firstHit P (history z) = some t} := by
    intro t
    have : {z | firstHit P (history z) = some t} =
        {z | t ≤ (history z).length} ∩ {z | P ((history z).take t)} ∩
          ⋂ s ∈ {s : ℕ | s < t}, {z | ¬ P ((history z).take s)} := by
      ext z; simp [firstHit_eq_some_iff, and_assoc]
    rw [this]
    exact ((hle t).inter (hP t)).inter
      (MeasurableSet.biInter (Set.to_countable _) (fun s _ => (hP s).compl))
  have hnone : MeasurableSet {z | firstHit P (history z) = none} := by
    have : {z | firstHit P (history z) = none} = (⋃ t, {z | firstHit P (history z) = some t})ᶜ := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h t ht; rw [h] at ht; exact absurd ht (by simp)
      · intro h
        rcases hz : firstHit P (history z) with _ | t
        · rfl
        · exact absurd hz (h t)
    rw [this]; exact (MeasurableSet.iUnion hsome).compl
  -- three components
  have c1 : MeasurableSet {z | (∀ t, firstHit P (history z) = some t →
      cost z ((history z).take t) ≤ T) ∧ (∀ k, firstHit P (history z) = none →
      (history z).length = k → cost z ((history z).take k) ≤ T)} := by
    have e : {z | (∀ t, firstHit P (history z) = some t →
      cost z ((history z).take t) ≤ T) ∧ (∀ k, firstHit P (history z) = none →
      (history z).length = k → cost z ((history z).take k) ≤ T)} =
      (⋂ t, {z | firstHit P (history z) = some t → cost z ((history z).take t) ≤ T}) ∩
      (⋂ k, {z | firstHit P (history z) = none → (history z).length = k →
        cost z ((history z).take k) ≤ T}) := by
      ext z; simp
    rw [e]
    refine (MeasurableSet.iInter fun t => imp_meas (hsome t) (hcost t T)).inter
      (MeasurableSet.iInter fun k => imp_meas hnone (imp_meas (hlen k) (hcost k T)))
  have c2 : MeasurableSet {z | ∀ t ≤ (history z).length, ¬ P ((history z).take t) →
      answer z ((history z).take t) = none} := by
    have e : {z | ∀ t ≤ (history z).length, ¬ P ((history z).take t) →
      answer z ((history z).take t) = none} =
      ⋂ t, {z | t ≤ (history z).length → (¬ P ((history z).take t) →
        answer z ((history z).take t) = none)} := by
      ext z; simp
    rw [e]
    exact MeasurableSet.iInter fun t => imp_meas (hle t) (imp_meas (hP t).compl (hans t))
  have c3 : MeasurableSet {z | ∀ t, firstHit P (history z) = some t →
      ready z ((history z).take t)} := by
    have e : {z | ∀ t, firstHit P (history z) = some t → ready z ((history z).take t)} =
      ⋂ t, {z | firstHit P (history z) = some t → ready z ((history z).take t)} := by
      ext z; simp
    rw [e]
    exact MeasurableSet.iInter fun t => imp_meas (hsome t) (hready t)
  have : {z | cost z ((history z).take ((firstHit P (history z)).getD (history z).length)) ≤ T ∧
      (∀ t ≤ (history z).length, ¬ P ((history z).take t) →
        answer z ((history z).take t) = none) ∧
      (∀ t, firstHit P (history z) = some t → ready z ((history z).take t))} =
      {z | (∀ t, firstHit P (history z) = some t → cost z ((history z).take t) ≤ T) ∧
        (∀ k, firstHit P (history z) = none → (history z).length = k →
          cost z ((history z).take k) ≤ T)} ∩
      {z | ∀ t ≤ (history z).length, ¬ P ((history z).take t) →
        answer z ((history z).take t) = none} ∩
      {z | ∀ t, firstHit P (history z) = some t → ready z ((history z).take t)} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hc, h2, h3⟩
      refine ⟨⟨⟨?_, ?_⟩, h2⟩, h3⟩
      · intro t ht; simpa [ht] using hc
      · intro k hn hk; simpa [hn, hk] using hc
    · rintro ⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩
      refine ⟨?_, h2, h3⟩
      rcases hz : firstHit P (history z) with _ | t
      · simpa using h1' _ hz rfl
      · simpa using h1 t hz
  rw [this]
  exact (c1.inter c2).inter c3


lemma core {U W R Q : Type} {Ξ : Type} (M : HistoryModel U) (A : PrivateTapeExecution U W R Q)
    (P' : List U → Prop) (valid : List U → W → Prop) (T m : ℕ)
    (hmono : M.Monotone P') (π : OutputPolicy U W Ξ) (hπ : AdmissiblePolicy M π)
    (ξ : Ξ) (r : R)
    (hgood : (machineRun A r (interact (fun _ => some none) π ξ m).history).work ≤ T ∧
      NoEarly A r P' (interact (fun _ => some none) π ξ m).history ∧
      StoredAtHit A r P' valid (interact (fun _ => some none) π ξ m).history) :
    (machineRun A r
      ((interact (fun h => (machineRun A r h).observation) π ξ m).history.take
        ((firstHit P' (interact (fun h => (machineRun A r h).observation) π ξ m).history).getD
          (interact (fun h => (machineRun A r h).observation) π ξ m).history.length))).work ≤ T ∧
    NoEarly A r P' (interact (fun h => (machineRun A r h).observation) π ξ m).history ∧
    StoredAtHit A r P' valid (interact (fun h => (machineRun A r h).observation) π ξ m).history := by
  obtain ⟨hW, hNE, hSt⟩ := hgood
  set o1 : List U → Option (Option W) := fun h => (machineRun A r h).observation with ho1
  set o0 : List U → Option (Option W) := fun _ => some none with ho0
  set h0 := (interact o0 π ξ m).history with hh0
  have hlen0 : h0.length ≤ m := (interact_inv o0 π ξ m).1
  have hpre0 : ∀ j ≤ m, (interact o0 π ξ j).history = h0.take j :=
    fun j hj => interact_prefix o0 π ξ m j hj
  -- observations agree on non-P' prefixes of h0
  have hobs : ∀ j, ¬ P' (h0.take j) → o1 (h0.take j) = some none := by
    intro j hj
    have hj' : h0.take j = h0.take (min j h0.length) := by
      rw [List.take_eq_take_min]
    have hwork : (machineRun A r (h0.take j)).work ≤ T :=
      (machineRun_take_work_le A r h0 j).trans hW
    have := observation_eq_of_work A r _ T hwork
    have hans : (machineRun A r (h0.take j)).answer = none := by
      have := hNE (min j h0.length) (min_le_right _ _) (by rwa [← hj'])
      rwa [← hj'] at this
    simp only [ho1, this, hans]
  have hleg : M.Legal (interact o1 π ξ m).history := interact_legal M o1 π hπ ξ m
  set H := (interact o1 π ξ m).history with hH
  rcases hfh : firstHit P' h0 with _ | t0
  · -- never hit
    have hfn := (firstHit_eq_none_iff P' h0).mp hfh
    have hagree : interact o1 π ξ m = interact o0 π ξ m := by
      apply interact_agree
      intro j hj
      rw [hpre0 j hj]
      have hnP : ¬ P' (h0.take j) := by
        rw [List.take_eq_take_min]
        exact hfn _ (min_le_right _ _)
      exact hobs j hnP
    have hHh : H = h0 := by rw [hH, hagree]
    rw [hHh]
    refine ⟨?_, hNE, ?_⟩
    · simp only [hfh, Option.getD_none, List.take_length]; exact hW
    · intro t ht; rw [hfh] at ht; simp at ht
  · obtain ⟨ht0len, ht0P, ht0min⟩ := (firstHit_eq_some_iff P' h0 t0).mp hfh
    have ht0m : t0 ≤ m := ht0len.trans hlen0
    have hhist : (interact o1 π ξ t0).history = (interact o0 π ξ t0).history := by
      rcases t0 with _ | k
      · simp only [interact]
        rcases o1 [] with _ | a <;> rcases o0 [] with _ | b <;> simp [ho0]
      · have hag : interact o1 π ξ k = interact o0 π ξ k := by
          apply interact_agree
          intro j hj
          rw [hpre0 j (by omega)]
          exact hobs j (ht0min j (by omega))
        exact interact_hist_succ o1 o0 π ξ k hag
    have hHt : H.take t0 = h0.take t0 := by
      rw [← interact_prefix o1 π ξ m t0 ht0m, hhist, hpre0 t0 ht0m]
    have hlenH : t0 ≤ H.length := by
      have := congrArg List.length hHt
      simp only [List.length_take] at this
      omega
    have htakeH : ∀ s ≤ t0, H.take s = h0.take s := by
      intro s hs
      have : (H.take t0).take s = (h0.take t0).take s := by rw [hHt]
      simpa [List.take_take, Nat.min_eq_left hs] using this
    have hfH : firstHit P' H = some t0 := by
      rw [firstHit_eq_some_iff]
      refine ⟨hlenH, by rw [hHt]; exact ht0P, ?_⟩
      intro s hs
      rw [htakeH s hs.le]; exact ht0min s hs
    refine ⟨?_, ?_, ?_⟩
    · simp only [hfH, Option.getD_some, hHt]
      exact (machineRun_take_work_le A r h0 t0).trans hW
    · intro t ht hn
      by_cases hts : t ≤ t0
      · rw [htakeH t hts] at hn ⊢
        exact hNE t (hts.trans ht0len) hn
      · exfalso
        apply hn
        have hsplit : H.take t = H.take t0 ++ (H.take t).drop t0 := by
          have := List.take_append_drop t0 (H.take t)
          rw [List.take_take, Nat.min_eq_left (by omega)] at this
          exact this.symm
        rw [hsplit]
        apply hmono (H.take t0) ((H.take t).drop t0)
        · rw [← hsplit]; exact legal_take M hleg t
        · rw [hHt]; exact ht0P
    · intro t ht
      rw [hfH] at ht
      obtain rfl : t0 = t := Option.some.inj ht
      rw [hHt]
      exact hSt t0 hfh


end aux
end ObliviousAdaptive172.Parallel

open ObliviousAdaptive172.Parallel MeasureTheory

theorem solution
    {U W R Q : Type}
    [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
    (M : HistoryModel U) (A : PrivateTapeExecution U W R Q)
    (P P' P'' : List U → Prop) (valid : List U → W → Prop)
    (n : ℕ) (c : ℝ) (T m : ℕ) (hn : 2 ≤ n) (hc : 0 < c)
    (hmono : M.Monotone P ∧ M.Monotone P' ∧ M.Monotone P'')
    (himp : ∀ h, M.Legal h → (P h → P' h) ∧ (P' h → P'' h))
    (hwitness : ∀ h, M.Legal h → (P'' h ↔ ∃ w, valid h w))
    (hfixed : FixedOutput M A)
    (hoblivious : ∀ h, M.Legal h → h.length ≤ m →
      WithProbability μ (1 - (n : ℝ) ^ (-c)) (fun r =>
        (machineRun A r h).work ≤ T ∧ NoEarly A r P' h ∧ StoredAtHit A r P' valid h)) :
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
      (π : OutputPolicy U W Ξ), AdmissiblePolicy M π →
      let H := fun z : R × Ξ =>
        (interact (fun h => (machineRun A z.1 h).observation) π z.2 m).history
      ExecutionEventsMeasurable H
        (fun z h => (machineRun A z.1 h).answer)
        (fun z h => (machineRun A z.1 h).work) P'
        (fun z h => ∃ w, (machineRun A z.1 h).Stored w ∧ valid h w) →
      WithProbability (μ.prod ν) (1 - (n : ℝ) ^ (-c)) (fun z =>
        let h := H z
        (machineRun A z.1 (h.take ((firstHit P' h).getD h.length))).work ≤ T ∧
        NoEarly A z.1 P' h ∧ StoredAtHit A z.1 P' valid h) := by
  intro Ξ _ ν _ π hπ H hmeasH
  have hM := meas_good (history := H) (answer := fun z h => (machineRun A z.1 h).answer)
    (cost := fun z h => (machineRun A z.1 h).work) P'
    (fun z h => ∃ w, (machineRun A z.1 h).Stored w ∧ valid h w) T hmeasH
  refine ⟨_, hM, ?_, fun z hz => ?_⟩
  · rw [Measure.prod_apply_symm hM]
    calc ENNReal.ofReal (1 - (n : ℝ) ^ (-c)) = ∫⁻ _ξ, ENNReal.ofReal (1 - (n : ℝ) ^ (-c)) ∂ν := by
          simp
      _ ≤ _ := by
        apply lintegral_mono
        intro ξ
        have hl0 : M.Legal (interact (fun _ => (some none : Option (Option W))) π ξ m).history :=
          interact_legal M _ π hπ ξ m
        have hlen0 := (interact_inv (fun _ => (some none : Option (Option W))) π ξ m).1
        obtain ⟨E', hE'm, hE'p, hE'g⟩ := hoblivious _ hl0 hlen0
        refine hE'p.trans (measure_mono ?_)
        intro r hr
        have := core M A P' valid T m hmono.2.1 π hπ ξ r (hE'g r hr)
        exact this
  · exact hz
