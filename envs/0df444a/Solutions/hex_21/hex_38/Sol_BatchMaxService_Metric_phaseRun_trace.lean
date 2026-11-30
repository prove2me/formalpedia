-- Prove2me | solution 1 for BatchMaxService.Metric.phaseRun_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:12:28.841393+00:00
-- url     : https://prove2.me/submissions/25d8c743-e3be-482e-8915-112a9905fab1

import Theorems.hex_80.hex_02.Thm_BatchMaxService_Metric_openTraversal_spec
import Definitions.hex_3a.hex_2e.Def_BatchMaxService_Metric_PhaseAlgorithm
import Definitions.hex_6e.hex_fb.Def_BatchMaxService_Metric_PhaseTrace
namespace BatchMaxService.Metric.OpTrace
open BatchMaxService.Metric
variable {n : ℕ}
def lastPos : Fin n → Schedule n → Fin n
  | s, [] => s
  | s, e :: rest => lastPos (e.walk.getLast?.getD s) rest
def lastTime : ℝ → Schedule n → ℝ
  | t, [] => t
  | _, e :: rest => lastTime e.time rest
theorem follows_append (σ : Schedule n) (e : ServiceEvent n) :
    ∀ (s : Fin n) (t : ℝ), follows s t (σ ++ [e]) ↔
      follows s t σ ∧ lastTime t σ ≤ e.time ∧ e.walk.head? = some (lastPos s σ) := by
  induction σ with
  | nil => intro s t; simp [follows, lastTime, lastPos]
  | cons a rest ih =>
    intro s t
    simp only [List.cons_append, follows, lastTime, lastPos, ih]
    tauto
theorem lastPos_append (σ : Schedule n) (e : ServiceEvent n) :
    ∀ s : Fin n, lastPos s (σ ++ [e]) = e.walk.getLast?.getD (lastPos s σ) := by
  induction σ with
  | nil => intro s; simp [lastPos]
  | cons a rest ih => intro s; simp only [List.cons_append, lastPos, ih]
theorem lastTime_append (σ : Schedule n) (e : ServiceEvent n) :
    ∀ t : ℝ, lastTime t (σ ++ [e]) = e.time := by
  induction σ with
  | nil => intro t; simp [lastTime]
  | cons a rest ih => intro t; simp only [List.cons_append, lastTime, ih]
def served (σ : Schedule n) : Finset ℕ := (σ.map ServiceEvent.batch).foldl (· ∪ ·) ∅
theorem foldl_union_eq (l : List (Finset ℕ)) :
    ∀ a : Finset ℕ, l.foldl (· ∪ ·) a = a ∪ l.foldl (· ∪ ·) ∅ := by
  induction l with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih (a ∪ x), ih (∅ ∪ x)]
    simp [Finset.union_assoc]
theorem served_append (σ : Schedule n) (e : ServiceEvent n) :
    served (σ ++ [e]) = served σ ∪ e.batch := by
  simp [served, List.foldl_append]
theorem served_nil : served ([] : Schedule n) = ∅ := rfl
theorem batch_subset_served (σ : Schedule n) : ∀ e ∈ σ, e.batch ⊆ served σ := by
  induction σ with
  | nil => intro e he; simp at he
  | cons a rest ih =>
    intro e he
    have hs : served (a :: rest) = a.batch ∪ served rest := by
      simp only [served, List.map_cons, List.foldl_cons]
      rw [foldl_union_eq _ (∅ ∪ a.batch)]
      simp
    rw [hs]
    rcases List.mem_cons.1 he with rfl | he
    · exact Finset.subset_union_left
    · exact (ih e he).trans Finset.subset_union_right
def epsReqs : List ArrivalEpoch → Finset ℕ
  | [] => ∅
  | ep :: rest => ep.requests ∪ epsReqs rest
def GoodEps (I : RequestInput n) (eps : List ArrivalEpoch) : Prop :=
  (∀ ep ∈ eps, ∀ q ∈ ep.requests, q ∈ I.ids ∧ I.arrival q = ep.time) ∧
  eps.Pairwise (fun a b => a.time < b.time)
theorem mem_epsReqs {eps : List ArrivalEpoch} {q : ℕ} :
    q ∈ epsReqs eps ↔ ∃ ep ∈ eps, q ∈ ep.requests := by
  induction eps with
  | nil => simp [epsReqs]
  | cons a rest ih => simp [epsReqs, ih]
theorem GoodEps.tail {I : RequestInput n} {ep : ArrivalEpoch} {rest : List ArrivalEpoch}
    (h : GoodEps I (ep :: rest)) : GoodEps I rest :=
  ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), (List.pairwise_cons.1 h.2).2⟩
theorem GoodEps.disj {I : RequestInput n} {ep : ArrivalEpoch} {rest : List ArrivalEpoch}
    (h : GoodEps I (ep :: rest)) : Disjoint ep.requests (epsReqs rest) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  obtain ⟨e, he, hqe⟩ := mem_epsReqs.1 hq'
  have h1 := (h.1 ep (by simp) q hq).2
  have h2 := (h.1 e (List.mem_cons_of_mem _ he) q hqe).2
  have h3 := (List.pairwise_cons.1 h.2).1 e he
  linarith
theorem arrivalStream_good (I : RequestInput n) : GoodEps I (arrivalStream I) := by
  classical
  unfold arrivalStream
  constructor
  · intro ep hep q hq
    simp only [List.mem_map] at hep
    obtain ⟨t, -, rfl⟩ := hep
    simp only [Finset.mem_filter] at hq
    exact hq
  · rw [List.pairwise_map]
    have h1 := Finset.pairwise_sort (I.ids.image I.arrival) (· ≤ ·)
    have h2 := Finset.sort_nodup (I.ids.image I.arrival) (· ≤ ·)
    exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2
theorem arrivalStream_reqs (I : RequestInput n) : epsReqs (arrivalStream I) = I.ids := by
  classical
  ext q
  rw [mem_epsReqs]
  unfold arrivalStream
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨ep, ⟨t, _, rfl⟩, hq⟩
    exact (Finset.mem_filter.1 hq).1
  · intro hq
    exact ⟨_, ⟨I.arrival q, ⟨q, hq, rfl⟩, rfl⟩, Finset.mem_filter.2 ⟨hq, rfl⟩⟩
theorem arrivalStream_length (I : RequestInput n) : (arrivalStream I).length ≤ I.ids.card := by
  classical
  unfold arrivalStream
  simp only [List.length_map, Finset.length_sort]
  exact Finset.card_image_le
theorem arrivalStream_nonneg (I : RequestInput n) : ∀ ep ∈ arrivalStream I, 0 ≤ ep.time := by
  classical
  intro ep hep
  unfold arrivalStream at hep
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image] at hep
  obtain ⟨t, ⟨q, hq, rfl⟩, rfl⟩ := hep
  exact I.arrival_nonneg q hq
def chainEnd (I : RequestInput n) :
    Fin n → Option ℕ → Bool → ℝ → List (PhaseRecord n) → Fin n × Option ℕ × Bool × ℝ
  | s, p, b, lo, [] => (s, p, b, lo)
  | _, _, _, _, ph :: rest =>
      chainEnd I (I.location ph.last) (some ph.last) false (ph.start + ph.wait) rest
theorem chainEnd_append (I : RequestInput n) (ph : PhaseRecord n) (phs : List (PhaseRecord n)) :
    ∀ s p b lo, chainEnd I s p b lo (phs ++ [ph]) =
      (I.location ph.last, some ph.last, false, ph.start + ph.wait) := by
  induction phs with
  | nil => intro s p b lo; rfl
  | cons a rest ih => intro s p b lo; simp only [List.cons_append, chainEnd, ih]
theorem phaseChain_append [MetricSpace (Fin n)] (I : RequestInput n) (ph : PhaseRecord n)
    (phs : List (PhaseRecord n)) :
    ∀ s p b lo, PhaseChain I s p b lo phs →
      PhaseChain I (chainEnd I s p b lo phs).1 (chainEnd I s p b lo phs).2.1
        (chainEnd I s p b lo phs).2.2.1 (chainEnd I s p b lo phs).2.2.2 [ph] →
      PhaseChain I s p b lo (phs ++ [ph]) := by
  induction phs with
  | nil => intro s p b lo _ h; simpa [chainEnd] using h
  | cons a rest ih =>
    intro s p b lo h1 h2
    simp only [List.cons_append, PhaseChain] at h1 ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ih _ _ _ _ a10 h2⟩
theorem steiner_mono [MetricSpace (Fin n)] {A B : Finset (Fin n)} (h : A ⊆ B) :
    SteinerCost A ≤ SteinerCost B := by
  classical
  unfold SteinerCost
  apply Finset.inf_mono
  intro F hF
  simp only [Finset.mem_filter] at hF ⊢
  exact ⟨hF.1, hF.2.1, h.trans hF.2.2⟩
theorem walkLength_cons_cons [MetricSpace (Fin n)] (a b : Fin n) (l : List (Fin n)) :
    walkLength (a :: b :: l) = dist a b + walkLength (b :: l) := by
  simp [walkLength]
theorem walkLength_singleton [MetricSpace (Fin n)] (a : Fin n) : walkLength [a] = 0 := by
  simp [walkLength]
theorem dist_le_walkLength [MetricSpace (Fin n)] :
    ∀ (l : List (Fin n)) (a : Fin n), ∀ x ∈ a :: l, dist a x ≤ walkLength (a :: l) := by
  intro l
  induction l with
  | nil => intro a x hx; simp at hx; subst hx; simp [walkLength_singleton]
  | cons b rest ih =>
    intro a x hx
    rw [walkLength_cons_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [dist_self]
      have : 0 ≤ walkLength (b :: rest) := by
        unfold walkLength; apply List.sum_nonneg; intro y hy
        simp only [List.mem_map] at hy; obtain ⟨uv, -, rfl⟩ := hy; exact dist_nonneg
      linarith [dist_nonneg (x := x) (y := b)]
    · linarith [dist_triangle a b x, ih b x hx]
theorem walkLength_nonneg [MetricSpace (Fin n)] (l : List (Fin n)) : 0 ≤ walkLength l := by
  unfold walkLength; apply List.sum_nonneg; intro y hy
  simp only [List.mem_map] at hy; obtain ⟨uv, -, rfl⟩ := hy; exact dist_nonneg
theorem foldl_max_le (l : List ℝ) (M : ℝ) (hl : ∀ x ∈ l, x ≤ M) :
    ∀ a, a ≤ M → l.foldl max a ≤ M := by
  induction l with
  | nil => intro a ha; simpa using ha
  | cons x xs ih =>
    intro a ha
    simp only [List.foldl_cons]
    exact ih (fun y hy => hl y (by simp [hy])) _ (max_le ha (hl x (by simp)))
theorem foldl_max_ge (l : List ℝ) : ∀ a, a ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)
theorem batchDelay_le (I : RequestInput n) (e : ServiceEvent n) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ q ∈ e.batch, e.time - I.arrival q ≤ M) : batchDelay I e ≤ M := by
  unfold batchDelay
  apply foldl_max_le _ _ _ _ hM
  intro x hx
  simp only [List.mem_map, Finset.mem_toList] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact h q hq
theorem batchDelay_nonneg (I : RequestInput n) (e : ServiceEvent n) : 0 ≤ batchDelay I e :=
  foldl_max_ge _ 0
theorem cost_append [MetricSpace (Fin n)] (I : RequestInput n) (σ : Schedule n)
    (e : ServiceEvent n) :
    cost I (σ ++ [e]) = cost I σ + (walkLength e.walk + batchDelay I e) := by
  simp only [cost, movement, delay, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring
theorem treeWeight_pos [MetricSpace (Fin n)] (F : MetricTree n) (hF : IsTree F) (s x : Fin n)
    (hs : s ∈ F.vertices) (hx : x ∈ F.vertices) (hne : x ≠ s) : 0 < treeWeight F := by
  obtain ⟨h1, -, h3, -, h5⟩ := openTraversal_spec F hF s x hs hx
  set w := (openTraversal F s x).1
  have hxw : x ∈ w := h3 x hx
  cases hw : w with
  | nil => rw [hw] at h1; simp at h1
  | cons a l =>
    rw [hw] at h1 hxw h5
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have := dist_le_walkLength l a x hxw
    have hp : 0 < dist a x := dist_pos.2 (Ne.symm hne)
    linarith
theorem deadline_none (ρ : ℝ) (st : PhaseState n) (h : st.pending = ∅) :
    installedDeadline ρ st = none := by
  simp [installedDeadline, h]
theorem deadline_some (ρ : ℝ) (st : PhaseState n) (h : st.pending ≠ ∅) :
    installedDeadline ρ st = some (st.oldest + st.retained / ρ) := by
  simp [installedDeadline, h]
section
variable [MetricSpace (Fin n)] (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n)
theorem drive_none_nil (fuel : ℕ) (st : PhaseState n) (h : st.pending = ∅) :
    drive ρ f I (fuel + 1) [] st = ⟨st, [], true⟩ := by
  simp [drive, deadline_none ρ st h]
theorem drive_none_cons (fuel : ℕ) (ep : ArrivalEpoch) (rest : List ArrivalEpoch)
    (st : PhaseState n) (h : st.pending = ∅) :
    drive ρ f I (fuel + 1) (ep :: rest) st =
      drive ρ f I fuel rest (receiveEpoch f I { st with work := st.work + 6 } ep) := by
  simp [drive, deadline_none ρ st h]
theorem drive_some_nil (fuel : ℕ) (st : PhaseState n) (h : st.pending ≠ ∅) :
    drive ρ f I (fuel + 1) [] st =
      drive ρ f I fuel [] (fireTimer ρ I { st with work := st.work + 6 }) := by
  simp [drive, deadline_some ρ st h]
theorem drive_some_le (fuel : ℕ) (ep : ArrivalEpoch) (rest : List ArrivalEpoch)
    (st : PhaseState n) (h : st.pending ≠ ∅) (hle : ep.time ≤ st.oldest + st.retained / ρ) :
    drive ρ f I (fuel + 1) (ep :: rest) st =
      drive ρ f I fuel rest (receiveEpoch f I { st with work := st.work + 6 } ep) := by
  simp [drive, deadline_some ρ st h, hle]
theorem drive_some_gt (fuel : ℕ) (ep : ArrivalEpoch) (rest : List ArrivalEpoch)
    (st : PhaseState n) (h : st.pending ≠ ∅) (hlt : st.oldest + st.retained / ρ < ep.time) :
    drive ρ f I (fuel + 1) (ep :: rest) st =
      drive ρ f I fuel (ep :: rest) (fireTimer ρ I { st with work := st.work + 6 }) := by
  simp [drive, deadline_some ρ st h, not_le.2 hlt]
theorem receive_anchor (st : PhaseState n) (ep : ArrivalEpoch) :
    (receiveEpoch f I st ep).anchor = st.anchor := by
  unfold receiveEpoch; dsimp only; split_ifs <;> rfl
theorem receive_log (st : PhaseState n) (ep : ArrivalEpoch) :
    (receiveEpoch f I st ep).log =
      (if ep.requests.filter (fun q => I.location q = st.anchor) = ∅ then st.log
       else st.log ++ [⟨ep.time, [st.anchor], ep.requests.filter (fun q => I.location q = st.anchor)⟩]) := by
  unfold receiveEpoch; dsimp only; split_ifs <;> rfl
theorem receive_pending (st : PhaseState n) (ep : ArrivalEpoch) :
    (receiveEpoch f I st ep).pending =
      st.pending ∪ (ep.requests \ ep.requests.filter (fun q => I.location q = st.anchor)) := by
  by_cases hP : st.pending ∪ (ep.requests \ ep.requests.filter (fun q => I.location q = st.anchor)) = ∅
  · have : (receiveEpoch f I st ep).pending = st.pending := by
      unfold receiveEpoch; dsimp only; rw [dif_pos hP]
    rw [this, hP]; exact (Finset.union_eq_empty.1 hP).1
  · unfold receiveEpoch; dsimp only; rw [dif_neg hP]
theorem receive_busy (st : PhaseState n) (ep : ArrivalEpoch)
    (hP : st.pending ∪ (ep.requests \ ep.requests.filter (fun q => I.location q = st.anchor)) ≠ ∅) :
    (receiveEpoch f I st ep).oldest = (if st.pending = ∅ then ep.time else st.oldest) ∧
    (receiveEpoch f I st ep).retained = max (if st.pending = ∅ then 0 else st.retained)
      (treeWeight (f (insert st.anchor ((st.pending ∪ (ep.requests \ ep.requests.filter
        (fun q => I.location q = st.anchor))).image I.location))).1) ∧
    (receiveEpoch f I st ep).current = (f (insert st.anchor ((st.pending ∪ (ep.requests \
        ep.requests.filter (fun q => I.location q = st.anchor))).image I.location))).1 := by
  unfold receiveEpoch; dsimp only; rw [dif_neg hP]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem fire_eq (ρ : ℝ) (st : PhaseState n) (q : ℕ) (hq : (st.pending.sort (· ≤ ·)).head? = some q) :
    fireTimer ρ I st = ⟨I.location q, ∅, 0, 0, ⟨∅, ∅⟩,
      st.log ++ [⟨st.oldest + st.retained / ρ, (openTraversal st.current st.anchor (I.location q)).1,
        st.pending⟩],
      st.work + (openTraversal st.current st.anchor (I.location q)).2 + 10 * (st.pending.card + 1)^2 +
        4 * st.log.length + 10⟩ := by
  unfold fireTimer
  dsimp only
  rw [hq]
theorem sort_head (s : Finset ℕ) (h : s ≠ ∅) : ∃ q, (s.sort (· ≤ ·)).head? = some q ∧ q ∈ s := by
  cases hl : s.sort (· ≤ ·) with
  | nil =>
    have h0 := Finset.length_sort (s := s) (· ≤ ·)
    rw [hl] at h0
    exact absurd (Finset.card_eq_zero.1 h0.symm) h
  | cons a l =>
    refine ⟨a, rfl, ?_⟩
    rw [← Finset.mem_sort (· ≤ ·), hl]; simp
end
section Inv
variable [MetricSpace (Fin n)]
def LoOK (b : Bool) (lo x : ℝ) : Prop := if b then lo ≤ x else lo < x
theorem LoOK.le {b : Bool} {lo x : ℝ} (h : LoOK b lo x) : lo ≤ x := by
  unfold LoOK at h; split_ifs at h <;> linarith
theorem LoOK.mono {b : Bool} {lo x y : ℝ} (h : LoOK b lo x) (hxy : x ≤ y) : LoOK b lo y := by
  unfold LoOK at h ⊢; split_ifs at h ⊢ <;> linarith
structure Inv (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (eps : List ArrivalEpoch)
    (st : PhaseState n) (phs : List (PhaseRecord n)) (tp : ℝ) : Prop where
  good : GoodEps I eps
  after : ∀ ep ∈ eps, tp ≤ ep.time
  fol : follows I.start 0 st.log
  pos : lastPos I.start st.log = st.anchor
  ltime : lastTime 0 st.log ≤ tp
  bok : ∀ e ∈ st.log, ∀ q ∈ e.batch, q ∈ I.ids ∧ I.arrival q ≤ e.time ∧ I.location q ∈ e.walk
  pw : st.log.Pairwise (fun e f => Disjoint e.batch f.batch)
  part : served st.log ∪ st.pending ∪ epsReqs eps = I.ids
  d1 : Disjoint (served st.log) st.pending
  d2 : Disjoint (served st.log ∪ st.pending) (epsReqs eps)
  chain : PhaseChain I I.start none true 0 phs
  phd : (phs.map PhaseRecord.reqs).Pairwise Disjoint
  phs_sub : ∀ ph ∈ phs, ph.reqs ⊆ served st.log
  anc : st.anchor = (chainEnd I I.start none true 0 phs).1
  costle : cost I st.log ≤ (2 * ρ + 1) * (phs.map PhaseRecord.wait).sum
  idle : st.pending = ∅ → ∀ ep ∈ eps,
    LoOK (chainEnd I I.start none true 0 phs).2.2.1 (chainEnd I I.start none true 0 phs).2.2.2 ep.time
  busy : st.pending ≠ ∅ →
    LoOK (chainEnd I I.start none true 0 phs).2.2.1 (chainEnd I I.start none true 0 phs).2.2.2
      st.oldest ∧
    (∀ q ∈ st.pending, st.oldest ≤ I.arrival q ∧ I.arrival q ≤ tp ∧ I.location q ≠ st.anchor) ∧
    tp ≤ st.oldest + st.retained / ρ ∧
    st.current = (f (insert st.anchor (st.pending.image I.location))).1 ∧
    0 < treeWeight st.current ∧ treeWeight st.current ≤ st.retained ∧
    ENNReal.ofReal st.retained ≤
      ENNReal.ofReal ρ * SteinerCost (insert st.anchor (st.pending.image I.location))
theorem Inv.work {ρ : ℝ} {f : TreeProcedure n} {I : RequestInput n} {eps : List ArrivalEpoch}
    {st : PhaseState n} {phs : List (PhaseRecord n)} {tp : ℝ} (h : Inv ρ f I eps st phs tp) (w : ℕ) :
    Inv ρ f I eps { st with work := w } phs tp := { h with }
theorem inv_init (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (hρ : 0 < ρ) :
    Inv ρ f I (arrivalStream I) (initialState I) [] 0 where
  good := arrivalStream_good I
  after := arrivalStream_nonneg I
  fol := trivial
  pos := rfl
  ltime := le_rfl
  bok := by intro e he; simp [initialState] at he
  pw := List.Pairwise.nil
  part := by simp [initialState, served, arrivalStream_reqs]
  d1 := by simp [initialState, served]
  d2 := by simp [initialState, served]
  chain := trivial
  phd := List.Pairwise.nil
  phs_sub := by intro ph h; simp at h
  anc := rfl
  costle := by simp [initialState, cost, movement, delay]
  idle := by
    intro _ ep hep
    simp only [chainEnd, LoOK, if_true]
    exact arrivalStream_nonneg I ep hep
  busy := by intro h; exact absurd rfl h
end Inv
section Receive
variable [MetricSpace (Fin n)]
theorem batchDelay_zero (I : RequestInput n) (e : ServiceEvent n)
    (h : ∀ q ∈ e.batch, I.arrival q = e.time) : batchDelay I e = 0 :=
  le_antisymm (batchDelay_le I e 0 le_rfl (fun q hq => by rw [h q hq]; simp))
    (batchDelay_nonneg I e)
theorem inv_receive (ρ : ℝ) (hρ : 0 < ρ) (f : TreeProcedure n) (hf : TreeApproximation ρ f)
    (I : RequestInput n) (ep : ArrivalEpoch) (rest : List ArrivalEpoch) (st : PhaseState n)
    (phs : List (PhaseRecord n)) (tp : ℝ) (h : Inv ρ f I (ep :: rest) st phs tp)
    (hle : st.pending ≠ ∅ → ep.time ≤ st.oldest + st.retained / ρ) :
    Inv ρ f I rest (receiveEpoch f I st ep) phs ep.time := by
  classical
  set hits := ep.requests.filter (fun q => I.location q = st.anchor) with hhits
  set away := ep.requests \ hits with haway
  set P := st.pending ∪ away with hP
  have hreq : ∀ q ∈ ep.requests, q ∈ I.ids ∧ I.arrival q = ep.time := h.good.1 ep (by simp)
  have hdisj : Disjoint ep.requests (epsReqs rest) := h.good.disj
  have htp : tp ≤ ep.time := h.after ep (by simp)
  have hanc : (receiveEpoch f I st ep).anchor = st.anchor := receive_anchor f I st ep
  have hpend : (receiveEpoch f I st ep).pending = P := receive_pending f I st ep
  have hlog : (receiveEpoch f I st ep).log =
      (if hits = ∅ then st.log else st.log ++ [⟨ep.time, [st.anchor], hits⟩]) := receive_log f I st ep
  have hhitsub : hits ⊆ ep.requests := Finset.filter_subset _ _
  have hd1 := h.d1
  have hd2 := h.d2
  have hpart := h.part
  have hsdisj : Disjoint (served st.log) hits := by
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    exact Finset.disjoint_left.1 hd2 (Finset.mem_union_left _ hq)
      (by show q ∈ ep.requests ∪ epsReqs rest; exact Finset.mem_union_left _ (hhitsub hq'))
  have L : follows I.start 0 (receiveEpoch f I st ep).log ∧
      lastPos I.start (receiveEpoch f I st ep).log = st.anchor ∧
      lastTime 0 (receiveEpoch f I st ep).log ≤ ep.time ∧
      (∀ e ∈ (receiveEpoch f I st ep).log, ∀ q ∈ e.batch,
        q ∈ I.ids ∧ I.arrival q ≤ e.time ∧ I.location q ∈ e.walk) ∧
      (receiveEpoch f I st ep).log.Pairwise (fun e f => Disjoint e.batch f.batch) ∧
      served (receiveEpoch f I st ep).log = served st.log ∪ hits ∧
      cost I (receiveEpoch f I st ep).log = cost I st.log := by
    rw [hlog]
    split_ifs with hh
    · refine ⟨h.fol, h.pos, h.ltime.trans htp, h.bok, h.pw, by rw [hh]; simp, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [follows_append]
        exact ⟨h.fol, h.ltime.trans htp, by simp [h.pos]⟩
      · rw [lastPos_append]; simp
      · rw [lastTime_append]
      · intro e he q hq
        rcases List.mem_append.1 he with he | he
        · exact h.bok e he q hq
        · simp only [List.mem_singleton] at he
          subst he
          have hq' : q ∈ hits := hq
          rw [hhits, Finset.mem_filter] at hq'
          refine ⟨(hreq q hq'.1).1, (hreq q hq'.1).2.le, ?_⟩
          simp [hq'.2]
      · rw [List.pairwise_append]
        refine ⟨h.pw, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact hsdisj.mono_left (batch_subset_served _ a ha)
      · rw [served_append]
      · rw [cost_append, walkLength_singleton]
        rw [batchDelay_zero I _ (fun q hq => by
          have hq' : q ∈ hits := hq
          rw [hhits, Finset.mem_filter] at hq'
          exact (hreq q hq'.1).2)]
        ring
  obtain ⟨Lfol, Lpos, Ltime, Lbok, Lpw, Lserved, Lcost⟩ := L
  have memP : ∀ q, q ∈ P ↔ q ∈ st.pending ∨ (q ∈ ep.requests ∧ I.location q ≠ st.anchor) := by
    intro q; simp only [hP, haway, hhits, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have memH : ∀ q, q ∈ hits ↔ q ∈ ep.requests ∧ I.location q = st.anchor := by
    intro q; simp [hhits]
  have hpartmem : ∀ q, q ∈ I.ids ↔ q ∈ served st.log ∨ q ∈ st.pending ∨ q ∈ ep.requests ∨
      q ∈ epsReqs rest := by
    intro q; rw [← hpart]; simp [epsReqs]
  have hd1m : ∀ q, q ∈ served st.log → q ∉ st.pending := fun q a b => Finset.disjoint_left.1 hd1 a b
  have hd2m : ∀ q, q ∈ served st.log ∨ q ∈ st.pending → q ∉ ep.requests ∧ q ∉ epsReqs rest := by
    intro q hq
    have := Finset.disjoint_left.1 hd2 (by simpa [Finset.mem_union] using hq)
    simp only [epsReqs, Finset.mem_union, not_or] at this
    exact this
  have hdism : ∀ q, q ∈ ep.requests → q ∉ epsReqs rest := fun q a b => Finset.disjoint_left.1 hdisj a b
  refine
    { good := h.good.tail
      after := fun e he => le_of_lt ((List.pairwise_cons.1 h.good.2).1 e he)
      fol := Lfol
      pos := by rw [Lpos, hanc]
      ltime := Ltime
      bok := Lbok
      pw := Lpw
      part := ?_
      d1 := ?_
      d2 := ?_
      chain := h.chain
      phd := h.phd
      phs_sub := fun ph hph => (h.phs_sub ph hph).trans (by rw [Lserved]; exact Finset.subset_union_left)
      anc := by rw [hanc]; exact h.anc
      costle := by rw [Lcost]; exact h.costle
      idle := ?_
      busy := ?_ }
  · rw [Lserved, hpend]
    ext q
    rw [hpartmem]
    simp only [Finset.mem_union, memP, memH]
    constructor
    · intro hq; tauto
    · intro hq
      by_cases hl : I.location q = st.anchor <;> tauto
  · rw [Lserved, hpend]
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    rw [Finset.mem_union, memH] at hq
    rw [memP] at hq'
    rcases hq with hq | hq <;> rcases hq' with hq' | hq'
    · exact hd1m q hq hq'
    · exact (hd2m q (Or.inl hq)).1 hq'.1
    · exact (hd2m q (Or.inr hq')).1 hq.1
    · exact hq'.2 hq.2
  · rw [Lserved, hpend]
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    simp only [Finset.mem_union, memP, memH] at hq
    rcases hq with (hq | hq) | (hq | hq)
    · exact (hd2m q (Or.inl hq)).2 hq'
    · exact hdism q hq.1 hq'
    · exact (hd2m q (Or.inr hq)).2 hq'
    · exact hdism q hq.1 hq'
  · intro hP0 e he
    rw [hpend] at hP0
    have hp0 : st.pending = ∅ := (Finset.union_eq_empty.1 hP0).1
    exact (h.idle hp0 e (List.mem_cons_of_mem _ he)).mono le_rfl
  · intro hPne
    rw [hpend] at hPne
    obtain ⟨hold, hret, hcur⟩ := receive_busy f I st ep hPne
    rw [hanc, hpend, hold, hret, hcur]
    set A := insert st.anchor (P.image I.location) with hA
    have hAne : A.Nonempty := ⟨st.anchor, Finset.mem_insert_self _ _⟩
    obtain ⟨htree, hAsub, hwle⟩ := hf A hAne
    obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.2 hPne
    have hq0loc : I.location q0 ≠ st.anchor := by
      rcases (memP q0).1 hq0 with hq | hq
      · exact ((h.busy (Finset.ne_empty_of_mem hq)).2.1 q0 hq).2.2
      · exact hq.2
    have hwpos : 0 < treeWeight (f A).1 :=
      treeWeight_pos _ htree st.anchor (I.location q0) (hAsub (Finset.mem_insert_self _ _))
        (hAsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq0))) hq0loc
    by_cases hp : st.pending = ∅
    · simp only [hp, if_true]
      have hidle := h.idle hp ep (by simp)
      refine ⟨hidle, ?_, ?_, by first | rfl | trivial, hwpos, le_max_right _ _, ?_⟩
      · intro q hq
        rcases (memP q).1 hq with hq | hq
        · rw [hp] at hq; simp at hq
        · exact ⟨(hreq q hq.1).2.ge, (hreq q hq.1).2.le, hq.2⟩
      · have : 0 ≤ max 0 (treeWeight (f A).1) / ρ := div_nonneg (le_max_left _ _) hρ.le
        linarith
      · rw [ENNReal.ofReal_max]
        refine max_le (by simp) hwle
    · simp only [hp, if_false]
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.busy hp
      refine ⟨b1, ?_, ?_, by first | rfl | trivial, hwpos, le_max_right _ _, ?_⟩
      · intro q hq
        rcases (memP q).1 hq with hq | hq
        · exact ⟨(b2 q hq).1, (b2 q hq).2.1.trans htp, (b2 q hq).2.2⟩
        · obtain ⟨q1, hq1⟩ := Finset.nonempty_iff_ne_empty.2 hp
          have := b2 q1 hq1
          refine ⟨?_, (hreq q hq.1).2.le, hq.2⟩
          rw [(hreq q hq.1).2]; linarith [this.1, this.2.1]
      · have h1 := hle hp
        have : st.retained / ρ ≤ max st.retained (treeWeight (f A).1) / ρ :=
          div_le_div_of_nonneg_right (le_max_left _ _) hρ.le
        linarith
      · rw [ENNReal.ofReal_max]
        refine max_le (b7.trans ?_) hwle
        gcongr
        exact steiner_mono (Finset.insert_subset_insert _ (Finset.image_subset_image
          (Finset.subset_union_left)))
end Receive
section Fire
variable [MetricSpace (Fin n)]
theorem inv_fire (ρ : ℝ) (hρ : 0 < ρ) (f : TreeProcedure n) (hf : TreeApproximation ρ f)
    (I : RequestInput n) (eps : List ArrivalEpoch) (st : PhaseState n)
    (phs : List (PhaseRecord n)) (tp : ℝ) (h : Inv ρ f I eps st phs tp) (hp : st.pending ≠ ∅)
    (hgt : ∀ ep ∈ eps, st.oldest + st.retained / ρ < ep.time) :
    ∃ ph : PhaseRecord n,
      Inv ρ f I eps (fireTimer ρ I st) (phs ++ [ph]) (st.oldest + st.retained / ρ) := by
  classical
  obtain ⟨q, hqhead, hq⟩ := sort_head st.pending hp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.busy hp
  set c := st.oldest + st.retained / ρ with hc
  set A := insert st.anchor (st.pending.image I.location) with hA
  have hAne : A.Nonempty := ⟨st.anchor, Finset.mem_insert_self _ _⟩
  obtain ⟨htree, hAsub, -⟩ := hf A hAne
  rw [← b4] at htree hAsub
  have hanchV : st.anchor ∈ st.current.vertices := hAsub (Finset.mem_insert_self _ _)
  have hlocV : ∀ q' ∈ st.pending, I.location q' ∈ st.current.vertices :=
    fun q' hq' => hAsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq'))
  obtain ⟨t1, t2, t3, -, t4⟩ := openTraversal_spec st.current htree st.anchor (I.location q)
    hanchV (hlocV q hq)
  set tour := (openTraversal st.current st.anchor (I.location q)).1 with htour
  set e : ServiceEvent n := ⟨c, tour, st.pending⟩ with he
  set ph : PhaseRecord n := ⟨st.anchor, (chainEnd I I.start none true 0 phs).2.1, st.pending,
    st.oldest, st.retained / ρ, q⟩ with hph
  refine ⟨ph, ?_⟩
  rw [fire_eq I ρ st q hqhead]
  have hpartmem : ∀ q', q' ∈ st.pending → q' ∈ I.ids := fun q' hq' => by
    rw [← h.part]; simp [hq']
  have hwait : 0 < st.retained / ρ := div_pos (b5.trans_le b6) hρ
  have hsub_e : ∀ a ∈ phs, Disjoint a.reqs st.pending := fun a ha =>
    h.d1.mono_left (h.phs_sub a ha)
  have hend := chainEnd_append I ph phs I.start none true 0
  refine
    { good := h.good
      after := fun ep hep => (hgt ep hep).le
      fol := ?_
      pos := ?_
      ltime := ?_
      bok := ?_
      pw := ?_
      part := ?_
      d1 := by simp
      d2 := ?_
      chain := ?_
      phd := ?_
      phs_sub := ?_
      anc := ?_
      costle := ?_
      idle := ?_
      busy := fun h0 => absurd rfl h0 }
  · show follows I.start 0 (st.log ++ [e])
    rw [follows_append]
    exact ⟨h.fol, h.ltime.trans b3, by rw [h.pos]; exact t1⟩
  · show lastPos I.start (st.log ++ [e]) = I.location q
    rw [lastPos_append]; show tour.getLast?.getD _ = _; rw [t2]; rfl
  · show lastTime 0 (st.log ++ [e]) ≤ c
    rw [lastTime_append]
  · show ∀ e' ∈ st.log ++ [e], ∀ q' ∈ e'.batch, q' ∈ I.ids ∧ I.arrival q' ≤ e'.time ∧
      I.location q' ∈ e'.walk
    intro e' he' q' hq'
    rcases List.mem_append.1 he' with he' | he'
    · exact h.bok e' he' q' hq'
    · simp only [List.mem_singleton] at he'
      subst he'
      exact ⟨hpartmem q' hq', (b2 q' hq').2.1.trans b3, t3 _ (hlocV q' hq')⟩
  · show (st.log ++ [e]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨h.pw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact h.d1.mono_left (batch_subset_served _ a ha)
  · show served (st.log ++ [e]) ∪ ∅ ∪ epsReqs eps = I.ids
    rw [served_append, ← h.part]; simp [he]
  · show Disjoint (served (st.log ++ [e]) ∪ ∅) (epsReqs eps)
    rw [served_append]; simpa using h.d2
  · apply phaseChain_append I ph phs I.start none true 0 h.chain
    simp only [PhaseChain]
    refine ⟨h.anc, rfl, b1, Finset.nonempty_iff_ne_empty.2 hp, fun q' hq' => hpartmem q' hq',
      hq, fun q' hq' => ⟨(b2 q' hq').1, (b2 q' hq').2.1.trans b3⟩, hwait, ?_, trivial⟩
    show ENNReal.ofReal (st.retained / ρ) ≤ SteinerCost A
    rw [ENNReal.ofReal_div_of_pos hρ]
    exact ENNReal.div_le_of_le_mul' b7
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h.phd, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    exact hsub_e a' ha'
  · show ∀ ph' ∈ phs ++ [ph], ph'.reqs ⊆ served (st.log ++ [e])
    intro ph' hph'
    rw [served_append]
    rcases List.mem_append.1 hph' with hph' | hph'
    · exact (h.phs_sub ph' hph').trans Finset.subset_union_left
    · simp only [List.mem_singleton] at hph'
      subst hph'
      exact Finset.subset_union_right
  · rw [hend]
  · show cost I (st.log ++ [e]) ≤ (2 * ρ + 1) * ((phs ++ [ph]).map PhaseRecord.wait).sum
    rw [cost_append, List.map_append, List.sum_append]
    have hd : batchDelay I e ≤ st.retained / ρ := by
      apply batchDelay_le I e _ hwait.le
      intro q' hq'
      show c - I.arrival q' ≤ st.retained / ρ
      have := (b2 q' hq').1
      linarith
    have hw : walkLength e.walk ≤ 2 * st.retained := t4.trans (by linarith)
    have hE : 2 * st.retained = 2 * ρ * (st.retained / ρ) := by field_simp
    have hc0 := h.costle
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith
  · intro _ ep hep
    rw [hend]
    show c < ep.time
    exact hgt ep hep
end Fire
section Drive
variable [MetricSpace (Fin n)]
def Final (ρ : ℝ) (I : RequestInput n) (r : RunResult n) : Prop :=
  r.finished = true ∧ r.undelivered = [] ∧ r.state.pending = ∅ ∧ Feasible I r.state.log ∧
    ∃ phs : List (PhaseRecord n), PhaseTrace I phs ∧
      cost I r.state.log ≤ (2 * ρ + 1) * (phs.map PhaseRecord.wait).sum
theorem final_of_inv (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (st : PhaseState n)
    (phs : List (PhaseRecord n)) (tp : ℝ) (h : Inv ρ f I [] st phs tp) (hp : st.pending = ∅) :
    Final ρ I ⟨st, [], true⟩ := by
  refine ⟨rfl, rfl, hp, ⟨h.fol, h.bok, h.pw, ?_⟩, phs, ⟨h.chain, h.phd⟩, h.costle⟩
  have := h.part
  rw [hp] at this
  simpa [epsReqs, served] using this
theorem drive_final (ρ : ℝ) (hρ : 0 < ρ) (f : TreeProcedure n) (hf : TreeApproximation ρ f)
    (I : RequestInput n) : ∀ (fuel : ℕ) (eps : List ArrivalEpoch) (st : PhaseState n)
    (phs : List (PhaseRecord n)) (tp : ℝ), Inv ρ f I eps st phs tp →
    2 * eps.length + (if st.pending = ∅ then 1 else 2) ≤ fuel →
    Final ρ I (drive ρ f I fuel eps st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro eps st phs tp _ hfuel
    split_ifs at hfuel <;> omega
  | succ fuel ih =>
    intro eps st phs tp h hfuel
    by_cases hp : st.pending = ∅
    · rw [if_pos hp] at hfuel
      cases eps with
      | nil =>
        rw [drive_none_nil ρ f I fuel st hp]
        exact final_of_inv ρ f I st phs tp h hp
      | cons ep rest =>
        rw [drive_none_cons ρ f I fuel ep rest st hp]
        have h' := inv_receive ρ hρ f hf I ep rest _ phs tp (h.work (st.work + 6))
          (fun h0 => absurd hp h0)
        refine ih rest _ phs ep.time h' ?_
        simp only [List.length_cons] at hfuel
        split_ifs <;> omega
    · rw [if_neg hp] at hfuel
      cases eps with
      | nil =>
        rw [drive_some_nil ρ f I fuel st hp]
        obtain ⟨ph, h'⟩ := inv_fire ρ hρ f hf I [] _ phs tp (h.work (st.work + 6)) hp
          (fun ep hep => by simp at hep)
        refine ih [] _ _ _ h' ?_
        have : (fireTimer ρ I { st with work := st.work + 6 }).pending = ∅ := by
          obtain ⟨q, hq, -⟩ := sort_head st.pending hp
          exact (congrArg PhaseState.pending (fire_eq I ρ { st with work := st.work + 6 } q hq)).trans rfl
        rw [if_pos this]
        simp only [List.length_nil] at hfuel ⊢
        omega
      | cons ep rest =>
        by_cases hle : ep.time ≤ st.oldest + st.retained / ρ
        · rw [drive_some_le ρ f I fuel ep rest st hp hle]
          have h' := inv_receive ρ hρ f hf I ep rest _ phs tp (h.work (st.work + 6))
            (fun _ => hle)
          refine ih rest _ phs ep.time h' ?_
          simp only [List.length_cons] at hfuel
          split_ifs <;> omega
        · push Not at hle
          rw [drive_some_gt ρ f I fuel ep rest st hp hle]
          have hgt : ∀ e ∈ ep :: rest, st.oldest + st.retained / ρ < e.time := by
            intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact hle
            · exact hle.trans ((List.pairwise_cons.1 h.good.2).1 e he)
          obtain ⟨ph, h'⟩ := inv_fire ρ hρ f hf I (ep :: rest) _ phs tp (h.work (st.work + 6)) hp hgt
          refine ih _ _ _ _ h' ?_
          have : (fireTimer ρ I { st with work := st.work + 6 }).pending = ∅ := by
            obtain ⟨q, hq, -⟩ := sort_head st.pending hp
            exact (congrArg PhaseState.pending (fire_eq I ρ { st with work := st.work + 6 } q hq)).trans rfl
          rw [if_pos this]
          simp only [List.length_cons] at hfuel ⊢
          omega
end Drive
end BatchMaxService.Metric.OpTrace
open BatchMaxService.Metric BatchMaxService.Metric.OpTrace in
theorem solution {n : ℕ} [MetricSpace (Fin n)] (ρ : ℝ) (hρ : 0 < ρ)
    (f : TreeProcedure n) (hf : TreeApproximation ρ f) (I : RequestInput n) :
    (phaseRun ρ f I).finished = true ∧ (phaseRun ρ f I).undelivered = [] ∧
    (phaseRun ρ f I).state.pending = ∅ ∧ Feasible I (phaseRun ρ f I).state.log ∧
    ∃ phs : List (PhaseRecord n), PhaseTrace I phs ∧
      cost I (phaseRun ρ f I).state.log ≤ (2 * ρ + 1) * (phs.map PhaseRecord.wait).sum := by
  have h := drive_final ρ hρ f hf I (2 * I.ids.card + 1) (arrivalStream I) (initialState I) [] 0
    (inv_init ρ f I hρ) (by
      have := arrivalStream_length I
      simp only [initialState, if_true]
      omega)
  exact h
