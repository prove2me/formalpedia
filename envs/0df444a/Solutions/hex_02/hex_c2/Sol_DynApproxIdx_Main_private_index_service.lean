-- Prove2me | solution 1 for DynApproxIdx.Main.private_index_service
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:36:20.858851+00:00
-- url     : https://prove2.me/submissions/e950fdb9-424f-4059-b7ac-97296b3debab
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fc.hex_09.Thm_DynApproxIdx_Main_greedy_prefix_edit_search
import Theorems.hex_02.hex_c5.Thm_DynApproxIdx_Main_sparse_block_recovery
import Theorems.hex_aa.hex_b1.Thm_DynApproxIdx_Main_anchor_record_charging
import Definitions.hex_9f.hex_3d.Def_DynApproxIdx_Main_PrivateServiceAssembly
import Theorems.hex_42.hex_48.Thm_DynApproxIdx_Main_PairedResources_dynamic_paired_errata_resource_bounds
import Theorems.hex_b9.hex_da.Thm_DynApproxIdx_Main_dynamic_paired_errata_mature_block
import Theorems.hex_68.hex_e6.Thm_DynApproxIdx_Main_dynamic_paired_errata_report
import Theorems.hex_94.hex_7f.Thm_DynApproxIdx_Main_native_range_tree_build_fragment
import Theorems.hex_cc.hex_5c.Thm_DynApproxIdx_Main_native_range_tree_erase_report_fragments
import Theorems.hex_e5.hex_36.Thm_DynApproxIdx_Main_native_range_tree_first_witness_fragment
import Theorems.hex_e7.hex_b4.Thm_DynApproxIdx_Main_native_dyadic_apply_point_deletes
import Theorems.hex_4e.hex_c0.Thm_DynApproxIdx_Main_native_dyadic_current_singleton
import Theorems.hex_6d.hex_8d.Thm_DynApproxIdx_Main_native_dyadic_reclaim_slot_slice
import Theorems.hex_7a.hex_99.Thm_DynApproxIdx_Main_native_dyadic_resume_range_build
import Theorems.hex_6f.hex_98.Thm_DynApproxIdx_Main_static_one_sided_errata_oracle_index
import Theorems.hex_ce.hex_4d.Thm_DynApproxIdx_Main_private_index_fragment_realization

open DynApproxIdx.Main DynApproxIdx.Main.PrivateServiceAssembly
private theorem published_eq {X Y : Set ℕ} (h : Published X Y) : X = Y := by
  cases h with
  | tiny => rfl
  | mature advance finished stable output quota start members b left right history chosen positive fits work constructed replay later =>
    exact (dynamic_paired_errata_mature_block advance finished stable output quota start members b left right history chosen positive fits work constructed replay later).2.2.2.2.2

private theorem patched {D E : Table} {T U : List ℕ} {erase add : Finset ℕ}
    (valid : D.valid T) (h : Patch D E T U erase add) : E.valid U := by
  intro id hi
  rw [h.domain, Finset.mem_union] at hi
  rcases hi with hold | new
  · obtain ⟨bounds,_,words,pair⟩ := h.retained id hold
    exact ⟨bounds, words.trans (((valid id (Finset.mem_sdiff.mp hold).1).2).trans pair)⟩
  · exact h.inserted id new

private theorem batch_sound {D : Table} {T P : List ℕ} {κ : QKind} {k : ℕ} {q : Plan}
    {jobs : List Job} {xs : Finset SplitRecord} {a z : ℕ}
    (valid : D.valid T) (h : Batch D P κ k q jobs xs a z) :
    (∀ r, r ∈ xs ↔ Eligible D T P κ k q jobs r) ∧ a ≤ z := by
  induction h with
  | nil => exact ⟨by simp [Eligible], le_rfl⟩
  | @more j jobs n d rect unit ordinal catalog report left right queryL queryR rangeL rangeR multL multR sides inserted shards hd physical ready oracle xs a z tail ih =>
    have H := dynamic_paired_errata_report (rect := rect) (unit := unit) (report := report)
      inserted shards hd (by
        intro i hi b hb
        have e := published_eq (ready i hi b hb)
        dsimp only
        rw [← e]
        exact oracle i hi b hb)
    refine ⟨?_, Nat.add_le_add (H.2.2.2.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left unit H.2.2.2.2.1) _)) ih.2⟩
    have equiv (id : ℕ) (mem : id ∈ D.atLevel j) :
        left id + right id ≤ k ↔ MatchPair κ P (q.split j.1) k (D.pair T id) := by
      rw [← (valid id (Finset.mem_filter.mp mem).1).2]
      constructor
      · intro le
        exact ⟨left id, by omega, (sides id mem _ (by omega)).1.mp le_rfl,
          (sides id mem (k-left id) (by omega)).2.mp (by omega)⟩
      · rintro ⟨i,hi,hl,hr⟩
        have l := (sides id mem i hi).1.mpr hl
        have r := (sides id mem (k-i) (by omega)).2.mpr hr
        omega
    intro r
    rw [Finset.mem_union,Finset.mem_image,ih.1]
    constructor
    · rintro (⟨id,hid,eq⟩|later)
      · rw [H.2.2.1] at hid
        obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hid
        exact ⟨j,List.mem_cons_self, id,hi,eq,(equiv id hi).mp hc⟩
      · obtain ⟨l,hl,rest⟩ := later
        exact ⟨l,List.mem_cons_of_mem j hl,rest⟩
    · rintro ⟨l,hl,id,hi,eq,hc⟩
      rcases List.mem_cons.mp hl with same|later
      · subst l
        refine Or.inl ⟨id,?_,eq⟩
        rw [H.2.2.1]
        exact Finset.mem_filter.mpr ⟨hi,(equiv id hi).mpr hc⟩
      · exact Or.inr ⟨l,later,id,hi,eq,hc⟩

private theorem positions (k : ℕ) (T P : List ℕ) (κ : QKind) (i : ℕ) :
    i ∈ occurrenceStarts k P T κ ↔ i ∈ queryPositions k P T κ := by
  classical
  unfold occurrenceStarts
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  cases κ <;> simp only [queryPositions,OccH,PMEdits.Main.Occ,Set.mem_ofPred_eq] at h <;> omega

namespace DynApproxIdx.Main.GreedyPrefix

/-- Truncating the reference at the full pattern length plus slack does not
modify the first unmatched pattern suffix, and truncates the reference suffix
by precisely the same slack. -/
private theorem strip_take_slack (p s : List ℕ) (z : ℕ) :
    strip p (s.take (p.length+z)) =
    ((strip p s).1, (strip p s).2.take ((strip p s).1.length+z)) := by
  induction p generalizing s with
  | nil => simp [strip]
  | cons x xs ih =>
    cases s with
    | nil => simp [strip]
    | cons y ys =>
      simp only [List.length_cons, show xs.length+1+z = xs.length+z+1 by omega, List.take_succ_cons, strip]
      split
      · exact ih ys
      · simp [List.length_cons, show xs.length+1+z = xs.length+z+1 by omega]

/-- The branch count of the verified approximate-prefix search depends only
on the first |p|+k reference tokens. This gives a bounded-lookahead property
even when the reference has an arbitrarily long suffix. -/
private theorem reports_take_slack (k : ℕ) (p s : List ℕ) :
    reports k p (s.take (p.length+k)) = reports k p s := by
  induction k generalizing p s with
  | zero => rw [reports, reports, strip_take_slack]
  | succ k ih =>
    rw [reports, reports, strip_take_slack]
    obtain ⟨a,b⟩ := strip p s
    cases a with
    | nil => rfl
    | cons x xs =>
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [List.length_cons, Prod.fst, Prod.snd]
        have htake : (y::ys).take (xs.length+1+(k+1)) =
            y::ys.take (xs.length+k+1) := by
          rw [show xs.length+1+(k+1) = xs.length+k+1+1 by omega, List.take_succ_cons]
        rw [htake]
        simp only
        have hDel : reports k xs (y::ys.take (xs.length+k+1)) = reports k xs (y::ys) := by
          calc
            _ = reports k xs ((y::ys.take (xs.length+k+1)).take (xs.length+k)) := (ih xs _).symm
            _ = reports k xs ((y::ys).take (xs.length+k)) := by
              congr 1
              rw [← htake, List.take_take, min_eq_left (by omega)]
            _ = _ := ih xs _
        have hIns : reports k (x::xs) (ys.take (xs.length+k+1)) = reports k (x::xs) ys := by
          simpa only [List.length_cons, show xs.length+1+k = xs.length+k+1 by omega] using ih (x::xs) ys
        have hSub : reports k xs (ys.take (xs.length+k+1)) = reports k xs ys := by
          calc
            _ = reports k xs ((ys.take (xs.length+k+1)).take (xs.length+k)) := (ih xs _).symm
            _ = reports k xs (ys.take (xs.length+k)) := by rw [List.take_take, min_eq_left (by omega)]
            _ = _ := ih xs _
        rw [hDel,hIns,hSub]

/-- Existence of a successful edit alignment to some prefix of s is unchanged
when retaining at most |p|+k reference symbols, by the verified greedy search. -/
private theorem short_prefix_exists (k : ℕ) (p s : List ℕ) :
    (∃ t ≤ s.length, PMEdits.Main.ed p (s.take t) ≤ k) ↔
      ∃ t ≤ min s.length (p.length+k), PMEdits.Main.ed p (s.take t) ≤ k := by
  rw [← (greedy_prefix_edit_search k p s).1, ← reports_take_slack k p s,
      (greedy_prefix_edit_search k p (s.take (p.length+k))).1]
  simp only [List.length_take, List.take_take]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, by simpa [min_comm] using ht, ?_⟩
    rw [min_eq_left (le_trans ht (Nat.min_le_left _ _))] at h
    exact h
  · rintro ⟨t, ht, h⟩
    refine ⟨t, by simpa [min_comm] using ht, ?_⟩
    rw [min_eq_left (le_trans ht (Nat.min_le_right _ _))]
    exact h

end DynApproxIdx.Main.GreedyPrefix
namespace DynApproxIdx.Main

open PMEdits.Main (frag ed Occ)

/-- Match a pattern against a prefix; this is the local interface used by the
window decomposition, independent of which starting coordinate is supplied. -/
private def PrefixMatch (k : ℕ) (P S : List ℕ) (kind : QKind) : Prop :=
  match kind with
  | .oneH | .allH => P.length ≤ S.length ∧ HammingSumset729.Approximation.distance P (S.take P.length) ≤ k
  | .oneE | .allE => ∃ t ≤ S.length, ed P (S.take t) ≤ k

private theorem queryPositions_iff_prefix (k : ℕ) (P T : List ℕ) (kind : QKind) (a : ℕ) :
    a ∈ queryPositions k P T kind ↔ a ≤ T.length ∧ PrefixMatch k P (T.drop a) kind := by
  cases kind with
  | oneH | allH =>
    simp only [queryPositions, OccH, Set.mem_ofPred_eq, PrefixMatch, List.length_drop, frag]
    rw [show a + P.length - a = P.length by omega]
    constructor
    · rintro ⟨h, hd⟩
      exact ⟨by omega, by omega, hd⟩
    · rintro ⟨ha, h, hd⟩
      exact ⟨by omega, hd⟩
  | oneE | allE =>
    simp only [queryPositions, Occ, Set.mem_ofPred_eq, PrefixMatch, List.length_drop, frag]
    constructor
    · rintro ⟨ha, e, hae, he, hd⟩
      exact ⟨ha, ⟨e-a, by omega, hd⟩⟩
    · rintro ⟨ha, t, ht, hd⟩
      exact ⟨ha, ⟨a+t, by omega, by omega, by simpa using hd⟩⟩

private theorem prefixMatch_take_sound {k q : ℕ} {P S : List ℕ} {kind : QKind} :
    PrefixMatch k P (S.take q) kind → PrefixMatch k P S kind := by
  cases kind with
  | oneH | allH =>
    simp only [PrefixMatch, List.length_take, List.take_take]
    rintro ⟨hlen, hd⟩
    have hq : P.length ≤ q := le_trans hlen (Nat.min_le_left _ _)
    rw [min_eq_left hq] at hd
    exact ⟨le_trans hlen (Nat.min_le_right _ _), hd⟩
  | oneE | allE =>
    simp only [PrefixMatch, List.length_take, List.take_take]
    rintro ⟨t, ht, hd⟩
    rw [min_eq_left (le_trans ht (Nat.min_le_left _ _))] at hd
    exact ⟨t, le_trans ht (Nat.min_le_right _ _), hd⟩

/-- A bounded-lookahead prefix query may be evaluated in a truncated window. -/
private theorem prefixMatch_take_complete {k q : ℕ} {P S : List ℕ} {kind : QKind}
    (hq : P.length+k ≤ q) :
    PrefixMatch k P S kind → PrefixMatch k P (S.take q) kind := by
  cases kind with
  | oneH | allH =>
    simp only [PrefixMatch, List.length_take, List.take_take]
    rintro ⟨hlen, hd⟩
    have hm : P.length ≤ q := by omega
    rw [min_eq_left hm]
    exact ⟨le_min hm hlen, hd⟩
  | oneE | allE =>
    simp only [PrefixMatch, List.length_take, List.take_take]
    intro he
    obtain ⟨t, ht, hd⟩ := (GreedyPrefix.short_prefix_exists k P S).mp he
    have htq : t ≤ q := (ht.trans (Nat.min_le_right _ _)).trans hq
    refine ⟨t, le_min htq (ht.trans (Nat.min_le_left _ _)), ?_⟩
    rw [min_eq_left htq]
    exact hd


private theorem window_iff {k lo hi a : ℕ} {P T : List ℕ} {kind : QKind} :
    a ∈ windowStarts k P T kind lo hi ↔
      lo ≤ a ∧ a ≤ T.length ∧ a ≤ hi ∧ PrefixMatch k P (frag T a hi) kind := by
  classical
  unfold windowStarts
  split
  · unfold occurrenceStarts
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, queryPositions_iff_prefix,
      frag, List.length_take, List.length_drop]
    constructor
    · rintro ⟨j, ⟨_, hj, hmatch⟩, rfl⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [List.drop_take, List.drop_drop] at hmatch
      rw [show hi-lo-j=hi-(lo+j) by omega] at hmatch
      exact hmatch
    · rintro ⟨ha, hat, hh', hm⟩
      refine ⟨a-lo, ⟨by omega, by omega, ?_⟩, by omega⟩
      rw [List.drop_take, List.drop_drop]
      rw [show lo+(a-lo) = a by omega, show hi-lo-(a-lo)=hi-a by omega]
      exact hm
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨_,_,_,_⟩
    omega

private theorem window_sound {k lo hi : ℕ} {P T : List ℕ} {kind : QKind} :
    windowStarts k P T kind lo hi ⊆ occurrenceStarts k P T kind := by
  intro a ha
  obtain ⟨_,le,_,ok⟩ := window_iff.mp ha
  exact (positions _ _ _ _ _).mpr ((queryPositions_iff_prefix _ _ _ _ _).mpr
    ⟨le,prefixMatch_take_sound ok⟩)

private theorem block_near {k : ℕ} {P T : List ℕ} {kind : QKind} (short : k < P.length)
    (i a : ℕ) (h : a ∈ extendedStarts k P T kind i) :
    i ≤ a / P.length ∧ a / P.length ≤ i + 2 := by
  obtain ⟨lo,_,hi,_⟩ := window_iff.mp h
  have pos : 0 < P.length := by omega
  refine ⟨(Nat.le_div_iff_mul_le pos).mpr lo, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ?_)⟩
  rw [Nat.succ_mul]
  omega

private theorem block_complete {k : ℕ} {P T : List ℕ} {kind : QKind} (short : k < P.length)
    (a : ℕ) (h : a ∈ occurrenceStarts k P T kind) :
    a ∈ extendedStarts k P T kind (a / P.length) := by
  obtain ⟨le,matchE⟩ := (queryPositions_iff_prefix _ _ _ _ _).mp ((positions _ _ _ _ _).mp h)
  have pos : 0 < P.length := by omega
  have hi : a < (a / P.length + 1) * P.length :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have slack : a + (P.length+k) ≤ (a/P.length+2)*P.length+k := by
    rw [show a/P.length+2=a/P.length+1+1 by omega, Nat.succ_mul]
    omega
  exact window_iff.mpr ⟨Nat.div_mul_le_self _ _, le, by omega,
    prefixMatch_take_complete (by omega) matchE⟩
end DynApproxIdx.Main

private theorem geometry {D : Table} {T P : List ℕ} {κ : QKind} {k : ℕ} {q : Plan}
    {owner : SplitRecord → ℕ} {xs : Finset SplitRecord}
    (pos : k < P.length) (loc : Locality D T P κ k q owner (occurrenceStarts k P T κ))
    (ex : ∀ r, r ∈ xs ↔ Eligible D T P κ k q q.calls r) :
    let a := trace T P κ k q xs owner
    let A := occurrenceStarts k P T κ
    AnchorGeometry k A a ∧ RecoveryGeometry T.length P.length A a.seeds a.raw := by
  classical
  constructor
  · constructor
    · intro r hr
      obtain ⟨j,hj,id,_,eq,_⟩ := (ex r).mp hr
      subst r
      exact (q.valid j hj).1
    · intro r hr
      obtain ⟨j,hj,id,_,eq,_⟩ := (ex r).mp hr
      subst r
      exact (q.valid j hj).2
    · intro r hr
      have he := (ex r).mp hr
      exact window_sound (loc.assign r he).1
    · exact fun r hr => (loc.assign r ((ex r).mp hr)).2.1
    · exact fun r hr => (loc.assign r ((ex r).mp hr)).2.2.1
    · exact fun r hr => (loc.assign r ((ex r).mp hr)).2.2.2
  · refine ⟨by omega, ?_, ?_, ?_, fun _ => window_sound, block_near pos, block_complete pos⟩
    · intro i hi
      unfold occurrenceStarts at hi
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    · intro i hi
      obtain ⟨r, hr, mem⟩ := Finset.mem_biUnion.mp hi
      exact window_sound mem
    · intro i hi
      by_cases h : ∃ b ∈ occurrenceStarts k P T κ, i < b ∧ b < i + P.length
      · exact Or.inr h
      · obtain ⟨r,he,hit⟩ := loc.isolated i hi (fun b hb lt => le_of_not_gt fun small => h ⟨b,hb,lt,small⟩)
        exact Or.inl (Finset.mem_biUnion.mpr ⟨r,(ex r).mpr he,hit⟩)

private theorem answer {T P out : List ℕ} {κ : QKind} {k : ℕ} {a : AnchorTrace}
    (g : RecoveryGeometry T.length P.length (occurrenceStarts k P T κ) a.seeds a.raw)
    (emit : TraceOutput T.length P.length κ a out) :
    AnswerOK k P T out κ := by
  obtain ⟨unique,exactHits,_⟩ := sparse_block_recovery _ _ _ _ _ g
  by_cases isAll : reportingKind κ = true
  · rw [TraceOutput, if_pos isAll] at emit
    have result : out.Nodup ∧ ∀ i, i ∈ out ↔ i ∈ queryPositions k P T κ :=
      ⟨emit.nodup_iff.mpr unique, fun i => emit.mem_iff.trans ((exactHits i).trans (positions _ _ _ _ _))⟩
    cases κ <;> first | exact result | contradiction
  · rw [TraceOutput, if_neg isAll] at emit
    have result : (out = [] ∧ queryPositions k P T κ = ∅) ∨
        ∃ i ∈ queryPositions k P T κ, out = [i] := by
      rcases emit with ⟨eq,empty⟩|⟨i,hi,eq⟩
      · refine Or.inl ⟨eq,Set.eq_empty_of_forall_notMem ?_⟩
        intro i hi
        have mem := (positions k T P κ i).mpr hi
        obtain ⟨r,hr,_⟩ := List.mem_flatMap.mp ((exactHits i).mpr mem)
        simp [recoveryOrder, empty, markedWalk] at hr
      · exact Or.inr ⟨i,(positions _ _ _ _ _).mp (g.seeds_sound hi),eq⟩
    cases κ <;> first | exact result | contradiction

private theorem observed_sound {D : Table} {T P out : List ℕ} {κ : QKind} {k : ℕ}
    {time B : ℝ} {bad : Prop} (valid : D.valid T) (h : Observed D T P κ k out time B bad) :
    AnswerOK k P T out κ ∧ (¬bad → time ≤ B) := by
  obtain ⟨q,xs,owner,paid,limit,base,rate,pos,batch,loc,emit,budget⟩ := h
  obtain ⟨ex,cost⟩ := batch_sound valid batch
  obtain ⟨anchor,recover⟩ := geometry pos loc ex
  refine ⟨answer recover emit, ?_⟩
  intro good
  specialize budget good
  split at budget
  · obtain ⟨_,nonneg,run,cap⟩ := budget
    have work := (anchor_record_charging _ _ _ _ _ anchor recover).2
    have realwork := (Nat.cast_le (α := ℝ)).mpr work
    rw [Nat.cast_mul] at realwork
    exact run.trans ((add_le_add (add_le_add_right (Nat.cast_le.mpr cost) base)
      (mul_le_mul_of_nonneg_left realwork nonneg)).trans cap)
  · exact budget

private theorem evidence_sound {D E : Table} {T U out : List ℕ} {o : Op} {k : ℕ}
    {time B : ℝ} {bad : Prop} (valid : D.valid T) (h : Evidence D E T U o k out time B bad) :
    E.valid U ∧ NativeRestrictedTrace.OperationResult k T o out ∧ (¬bad → time ≤ B) := by
  cases o with
  | qry κ P =>
    obtain ⟨same,txt,obs⟩ := h
    subst E U
    exact ⟨valid, observed_sound valid obs⟩
  | ins _ _ | del _ =>
    obtain ⟨erase,add,base,rate,_,patch,budget⟩ := h
    exact ⟨patched valid patch, trivial, fun good => (budget good).2.2.1.trans (budget good).2.2.2⟩

private theorem aggregate : AggregateBounds := by
  intro N k homes c L U book emit ingress edit data completed used pending ticks work hits reported hN hL hU cap staticBuild staticSpace staticQuery copiesNonneg rangesNonneg copies ranges pointBuild pointSpace pointDelete rectangle count stored unfinished build bookkeeping emitNonneg nhomes multiplicity query
  exact (PairedResources.dynamic_paired_errata_resource_bounds (ingress := ingress) (edit := edit)
    data completed used pending ticks work hits reported hN hL hU cap staticBuild staticSpace staticQuery
    copiesNonneg rangesNonneg copies ranges pointBuild pointSpace pointDelete rectangle count stored
    unfinished build bookkeeping emitNonneg nhomes multiplicity query).2.2.2.2

theorem solution : IndexEntry.Spec := by
  obtain ⟨c, hc, e, plan⟩ := private_index_fragment_realization
    native_range_tree_build_fragment
    native_range_tree_erase_report_fragments
    native_range_tree_first_witness_fragment
    native_dyadic_apply_point_deletes
    native_dyadic_current_singleton
    native_dyadic_reclaim_slot_slice
    native_dyadic_resume_range_build
    static_one_sided_errata_oracle_index aggregate
  refine ⟨c, hc, e, ?_⟩
  intro a ha
  obtain ⟨ed, qu, A, d, hA, H⟩ := plan a ha
  refine ⟨ed, qu, A, d, hA, ?_⟩
  intro k hk s σ hs hscale w hw
  obtain ⟨fault, I, hf, init, step⟩ := H k hk s σ hs hscale w hw
  refine ⟨fault, (fun η es ts coins m => ∃ D : Table, D.valid ts ∧ I η es ts D coins m), hf, ?_, ?_⟩
  · intro η
    obtain ⟨D, empty, start⟩ := init η
    exact ⟨D, fun id h => by simp [empty] at h, start⟩
  intro η i o ho
  obtain ⟨space, frag⟩ := step η i o ho
  refine ⟨?_, ?_⟩
  · rintro coins m ⟨D,_,rep⟩
    exact space D coins m rep
  intro direct R pc x hpc atCode args inv
  obtain ⟨D,valid,rep⟩ := inv
  obtain ⟨u,v,E,hu,hv,input,next,result⟩ := frag direct R pc x D hpc atCode args rep
  have split (j : ℕ) : DynBrooks.run R η x (u+j) = DynBrooks.run R η (DynBrooks.run R η x u) j := by
    unfold DynBrooks.run
    rw [Nat.add_comm u j, Function.iterate_add_apply]
  refine ⟨u+v, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : j < u
    · exact hu.1 j h
    rw [show j = u+(j-u) by omega, split]
    exact hv.1 _ (by omega)
  · intro j hj
    by_cases h : j ≤ u
    · exact hu.2.1 j h
    rw [show j = u+(j-u) by omega, split]
    exact hv.2.1 _ (by omega)
  · rw [split]
    refine ⟨input, fun j l r => (hv.2.2 j l r).trans (hu.2.2 j l r), ?_⟩
    rcases result with ⟨out, pc', output, evidence⟩ | ⟨same, txt, fail⟩
    · obtain ⟨ok, correct, time⟩ := evidence_sound valid evidence
      exact ⟨⟨E, ok, next⟩, Or.inl ⟨out,pc',output,correct,fun good => by rw [Nat.cast_add]; exact time good⟩⟩
    · exact ⟨⟨E, by rw [same, txt]; exact valid, next⟩, Or.inr fail⟩
