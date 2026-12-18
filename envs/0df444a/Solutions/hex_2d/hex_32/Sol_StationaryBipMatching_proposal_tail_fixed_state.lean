-- Prove2me | solution 1 for StationaryBipMatching.proposal_tail_fixed_state
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:27:01.130342+00:00
-- url     : https://prove2.me/submissions/0a3ae17b-9873-4995-838d-0acc5960fe85

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching MeasureTheory ProbabilityTheory
open Set
open scoped ENNReal Classical

private abbrev Coin := Set.Icc (0:ℝ) 1
private noncomputable abbrev U : Measure ℝ := volume.restrict (Icc 0 1)
private instance coinProbability : IsProbabilityMeasure U := ⟨by simp [U]⟩
private instance streamProbability : IsProbabilityMeasure uniformLaw := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => U))
  infer_instance

private lemma U_univ : U.real univ = 1 := by simp [measureReal_def]

private inductive CoinTree
  | leaf (hit : Bool)
  | test (p : ℝ) (yes no : CoinTree)
  | skip (next : CoinTree)

private def event : CoinTree → ℕ → Set (ℕ → ℝ)
  | .leaf b, _ => if b then univ else ∅
  | .skip T, n => event T (n+1)
  | .test p A B, n => ({u | u n < p} ∩ event A (n+1)) ∪
      ({u | ¬u n < p} ∩ event B (n+1))

private noncomputable def prob : CoinTree → ℝ
  | .leaf b => if b then 1 else 0
  | .skip T => prob T
  | .test p A B => U.real (Iio p) * prob A + (1-U.real (Iio p))*prob B

private lemma event_meas (T : CoinTree) (n : ℕ) : MeasurableSet (event T n) := by
  induction T generalizing n with
  | leaf b => cases b <;> simp [event]
  | skip _ h => exact h _
  | test p A B ha hb =>
    have h : MeasurableSet {u : ℕ → ℝ | u n < p} := measurableSet_lt (measurable_pi_apply n) measurable_const
    exact (h.inter (ha _)).union (h.compl.inter (hb _))

private def cyl (n : ℕ) (s : ℕ → Set ℝ) : Set (ℕ → ℝ) := Set.pi (Finset.range n) s

private lemma extend_cyl (n : ℕ) (s : ℕ → Set ℝ) (t : Set ℝ) :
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

private lemma below (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : U.real (Iio p) = p := by
  have he : Iio p ∩ Icc 0 1 = Ico 0 p := by
    ext x; simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]; constructor <;> rintro h
    · exact ⟨h.2.1,h.1⟩
    · exact ⟨h.2,h.1,h.2.le.trans hp'⟩
  simp [U,measureReal_def,Measure.restrict_apply measurableSet_Iio,he,hp]

private lemma eval_tree (T : CoinTree) (n : ℕ) (s : ℕ → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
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

private def Hit (C : Finset ℕ) (H : ℕ) : Prop := ∃ i ∈ C, i < H

private noncomputable def finish (n : ℕ) (s : PSState) (u : ℕ → ℝ) : Finset ℕ :=
  match s.pivot with
  | none => s.chosen
  | some (i,a) => if u n < a then insert i s.chosen else s.chosen

private noncomputable def decision (H : ℕ) : ℕ → List ℝ → PSState → CoinTree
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

private lemma decision_event (H n : ℕ) (l : List ℝ) (s : PSState) (u : ℕ → ℝ) :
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

private noncomputable def valAt (H : ℕ) (z : Option (ℕ × ℝ)) : ℝ :=
  match z with
  | none => 0
  | some (i,a) => if i < H then a else 0

private noncomputable def score (H : ℕ) (s : PSState) (rest : ℝ) : ℝ := by
  classical exact if Hit s.chosen H then 1 else min 1 (valAt H s.pivot + rest)

private lemma hit_insert (C : Finset ℕ) (i H : ℕ) :
    Hit (insert i C) H ↔ i < H ∨ Hit C H := by classical simp [Hit]

private lemma score_settle (C : Finset ℕ) (i H : ℕ) {a rest : ℝ} (hr : 0 ≤ rest) :
    score H (psSettle C i a) rest =
      (if Hit C H then 1 else min 1 ((if i<H then a else 0) + rest)) := by
  classical
  by_cases h : Hit C H <;> by_cases hi : i < H <;>
    by_cases h1 : a=1 <;> by_cases h0 : a=0 <;> simp [psSettle,h1,h0,score,h,hi,hit_insert,valAt,hr]

private def Valid (n : ℕ) (s : PSState) := ∀ i a, s.pivot = some (i,a) → i<n ∧ 0<a ∧ a<1

private lemma valid_settle (n i : ℕ) (C : Finset ℕ) {v : ℝ} (hi : i ≤ n)
    (h0 : 0 ≤ v) (h1 : v ≤ 1) : Valid (n+1) (psSettle C i v) := by
  intro k a h
  unfold psSettle at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨by omega,by grind,by grind⟩

private def remaining (H n : ℕ) (l : List ℝ) : ℝ := (l.take (H-n)).sum

private lemma remain_cons (H n : ℕ) (v : ℝ) (l : List ℝ) :
    remaining H n (v::l) = (if n<H then v else 0) + remaining H (n+1) l := by
  unfold remaining
  split_ifs with h
  · rw [show H-n = (H-(n+1))+1 by omega]; simp
  · simp [show H-n=0 by omega,show H-(n+1)=0 by omega]

private lemma remaining_nn (H n : ℕ) (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) :
    0 ≤ remaining H n l := List.sum_nonneg (fun a ha => hl a (List.mem_of_mem_take ha))

private lemma prob_step_small (H n i : ℕ) (hi : i < n) (C : Finset ℕ) (a v t : ℝ)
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

private lemma prob_step_large (H n i : ℕ) (hi : i<n) (C : Finset ℕ) (a v t : ℝ)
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

private lemma decision_prob (H n : ℕ) (l : List ℝ) (s : PSState)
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

private lemma prefix_probability (l : List ℝ) (H : ℕ) (hl : ∀ v ∈ l, 0≤v ∧ v≤1) :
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

private lemma partition_sorted {α : Type} (f : α → ℝ) (w : ℝ) (L : List α)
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

private lemma sorted_reward {m k : ℕ} (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) :
    (M.proposalOrder j L).Pairwise fun a b => M.reward b.2 j ≤ M.reward a.2 j := by
  unfold Market.proposalOrder
  apply List.Pairwise.imp _ (List.pairwise_mergeSort _ _ L)
  · intro a b h
    split at h <;> grind
  · intro a b c
    split_ifs <;> grind [Fin.ext_iff]
  · intro a b
    split_ifs <;> grind [Fin.ext_iff]

private lemma threshold_choice {α : Type} (f : α → ℝ) (w : ℝ) (hw : 0<w) (A B : List α)
    (ha : ∀ x ∈ A, w ≤ f x) (hb : ∀ x ∈ B, f x < w) (S : Finset ℕ) :
    (w ≤ (match (if h : S.Nonempty then (A++B)[S.min' h]? else none) with
      | some x => f x | none => 0)) ↔ Hit S A.length := by
  classical
  by_cases h : S.Nonempty
  · rw [dif_pos h]
    by_cases he : S.min' h < A.length
    · rw [List.getElem?_append_left he, List.getElem?_eq_getElem he]
      exact iff_of_true (ha _ (List.getElem_mem _)) ⟨_,S.min'_mem h,he⟩
    have hn : ¬Hit S A.length := by
      rintro ⟨i,hi,hi'⟩
      exact he ((S.min'_le i hi).trans_lt hi')
    rw [List.getElem?_append_right (by omega : A.length ≤ S.min' h)]
    cases eg : B[S.min' h-A.length]? with
    | none => simp [hw.not_ge,hn]
    | some z => simp [hn,(hb z (List.mem_of_getElem? eg)).not_ge]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h,Hit,hw.not_ge]

private lemma sum_types {m : ℕ} (q : Fin m → ℕ) (v : Fin m → ℝ) :
    ((countList q).map (fun a => v a.2)).sum = ∑ i, v i * q i := by
  let l := (List.finRange m).flatMap fun i => List.replicate (q i) i
  change (List.map (fun a : ℕ × Fin m => v a.2) (l.zipIdx.map (fun p => (p.2,p.1)))).sum = _
  rw [List.map_map]
  change (l.zipIdx.map (v ∘ Prod.fst)).sum = _
  rw [← List.map_map,List.zipIdx_map_fst]
  have aux (L : List (Fin m)) :
      ((L.flatMap fun i => List.replicate (q i) i).map v).sum =
        (L.map (fun i => v i * q i)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp [List.flatMap_cons,List.sum_replicate,ih,nsmul_eq_mul,mul_comm]
  rw [show l = _ from rfl,aux,← List.sum_toFinset _ (List.nodup_finRange _)]
  simp

theorem solution {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) (j : Fin k) (q : Fin m → ℕ) (w : ℝ) (hw : 0 < w) :
    uniformLaw {u | w ≤ M.proposalReward p j q u} =
      ENNReal.ofReal (min 1 (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), p i j * q i)) := by
  classical
  let L := M.proposalOrder j (countList q)
  obtain ⟨A,B,hL,hA,hB⟩ := partition_sorted _ w L (sorted_reward M j _)
  let probs := L.map (fun a => p a.2 j)
  have evt : {u | w ≤ M.proposalReward p j q u} =
      {u | Hit (pivotalSample probs u) A.length} := by
    ext u
    unfold Market.proposalReward Market.proposalChoice
    change (w ≤ (match (if h : (pivotalSample probs u).Nonempty then L[(pivotalSample probs u).min' h]? else none) with
      | some a => M.reward a.2 j | none => 0)) ↔ _
    rw [show L = A++B from hL]
    have hc := threshold_choice (fun a : ℕ × Fin m => M.reward a.2 j) w hw A B hA hB (pivotalSample probs u)
    generalize (if h : (pivotalSample probs u).Nonempty then (A++B)[(pivotalSample probs u).min' h]? else none) = z at hc ⊢
    cases z <;> exact hc
  have hsum : (probs.take A.length).sum = ∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), p i j * q i := by
    let g := fun a : ℕ × Fin m => if w ≤ M.reward a.2 j then p a.2 j else 0
    have hperm : L.Perm (countList q) := List.mergeSort_perm .. 
    calc
      _ = (A.map (fun a => p a.2 j)).sum := by simp [probs,hL,← List.map_take]
      _ = (L.map g).sum := by
        have ha : A.map g = A.map (fun a => p a.2 j) := List.map_congr_left (fun a ha => if_pos (hA a ha))
        have hb : B.map g = B.map (fun _ => (0:ℝ)) := List.map_congr_left (fun a hb => if_neg (hB a hb).not_ge)
        simp [hL,List.map_append,ha,hb]
      _ = ((countList q).map g).sum := (hperm.map g).sum_eq
      _ = _ := by
        have eq := sum_types q (fun i => if w ≤ M.reward i j then p i j else 0)
        simpa [g,Finset.sum_filter,ite_mul] using eq
  rw [evt,← hsum,← prefix_probability probs A.length (by
    intro a ha; obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha; exact hp _ _)]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
