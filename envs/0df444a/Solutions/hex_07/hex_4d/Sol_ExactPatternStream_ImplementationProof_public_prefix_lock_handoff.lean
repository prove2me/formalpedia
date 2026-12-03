-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.public_prefix_lock_handoff
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:51:52.079812+00:00
-- url     : https://prove2.me/submissions/1718da39-8b62-4a0b-b7f9-853dc5c9ddec

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_5e.hex_b6.Thm_ExactPatternStream_ImplementationProof_canonical_chunks

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

end ExactPatternStream.ResidualProof
end

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

private theorem lemma92StreamingTrigger_suffix_succ (u a : Label) (first : Bool) (S : List Label) (k : ℕ) :
    ActiveSuffix u first (S++[a]) (k+1) ↔ a=u ∧ ActiveSuffix u first S k := by
  have rep : List.replicate (k+1) u=List.replicate k u++[u] := List.replicate_succ'
  constructor
  · rintro ⟨U,he,hb⟩
    rw [rep,←List.append_assoc] at he
    have endp:=congrArg List.getLast? he
    have hu : a=u := by simpa using endp
    subst a
    exact ⟨rfl,U,List.append_cancel_right he,hb⟩
  · rintro ⟨rfl,U,he,hb⟩
    exact ⟨U,by rw [rep,←List.append_assoc,he],hb⟩

private theorem lemma92StreamingTrigger_eligible_succ (u a : Label) (c k : ℕ) (q : TriggerState c) (h : k < c) :
    eligible u (triggerRead u c q a) (k+1) ↔ a=u ∧ eligible u q k := by
  by_cases e : a=u
  · subst a
    change _ ↔ u=u ∧ _
    simp only [eligible,triggerRead,if_pos rfl,true_and]
    have hle : k+1 ≤ min (q.1.val+1) (c+1) ↔ k≤ q.1.val := by omega
    have hlt : k+1 < min (q.1.val+1) (c+1) ↔ k < q.1.val := by omega
    change (k+1 ≤ min (q.1.val+1) (c+1) ∧ (if k+1 < min (q.1.val+1) (c+1) then _ else _)=true) ↔ _
    by_cases small : k < q.1.val
    · simp [h,h.le,hle,small,hlt.mpr small]
    · simp [h,h.le,hle,small,mt hlt.mp small]
  · simp [eligible,triggerRead,e]

theorem trigger_suffix (u : Label) (c : ℕ) (first : Bool) (S : List Label) :
    ∀ k ≤ c, eligible u (S.foldl (triggerRead u c) (triggerStart c first)) k ↔ ActiveSuffix u first S k := by
  induction S using List.reverseRecOn with
  | nil =>
    intro k hk; cases k <;> simp [eligible,triggerStart,ActiveSuffix,boundary]
  | append_singleton S a ih =>
    intro k hk
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases k with
    | zero =>
      have act : ActiveSuffix u first (S++[a]) 0 ↔ alphaOf a=true := by simp [ActiveSuffix,boundary]
      rw [act]
      by_cases e : a=u
      · subst a; simp [eligible,triggerRead]
      · simp [eligible,triggerRead,e]
    | succ k => rw [lemma92StreamingTrigger_eligible_succ _ _ _ _ _ (by omega),lemma92StreamingTrigger_suffix_succ,ih k (by omega)]

theorem trigger_online (S : List Label) (A : List Bool) (u v a : Label) (c : ℕ) (first : Bool)
    (ann : ∀ j≤ S.length,A.getD j false=boundary first (S.take j)) :
    triggerHit u v c (S.foldl (triggerRead u c) (triggerStart c first)) a=true ↔
      ∃ x∈trigOcc (S++[a]) A u c v, x+c=S.length := by
  have hit (q : TriggerState c) : triggerHit u v c q a=true ↔ a=v ∧ eligible u q c := by
    simp [triggerHit,eligible,and_assoc]
  rw [hit,trigger_suffix _ _ _ _ _ le_rfl]
  constructor
  · rintro ⟨rfl,U,he,hb⟩
    have hx : U.length+c=S.length := by simp [he]
    refine ⟨U.length,List.mem_filter.mpr ⟨List.mem_range.mpr (by simp; omega),?_⟩,hx⟩
    apply decide_eq_true; constructor
    · simp [he,slice,List.append_assoc]; omega
    · rw [ann _ (by omega),he,List.take_left]; exact hb
  · rintro ⟨x,mem,fit⟩
    obtain ⟨eqn,on⟩:=of_decide_eq_true (List.mem_filter.mp mem).2
    have hle : x≤ S.length := by omega
    have hh : slice (S++[a]) x (x+c+1)=S.drop x++[a] := by
      unfold slice
      rw [List.drop_append_of_le_length hle,List.take_of_length_le (by simp; omega)]
    rw [hh] at eqn
    have ha : a=v := by simpa using congrArg List.getLast? eqn
    subst a
    refine ⟨rfl,S.take x,?_,?_⟩
    · rw [←List.append_cancel_right eqn,List.take_append_drop]
    · rw [←ann _ hle]; exact on

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportHash -/
section
namespace ExactPatternStream.OnlineReport

private theorem lemma92OnlineReportHash_sum_range_list {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem fingerprint_append_one {p : ℕ} (a : ZMod p) (X : List Leaf) (x : Leaf) :
    fR a (X ++ [x]) = ((fR a X).1 + 1, (fR a X).2 * a + fpEnc p x) := by
  apply Prod.ext
  · simp [fR]
  · simp only [fR, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      lemma92OnlineReportHash_sum_range_list, Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      have e : X.length - i = (X.length - 1 - i) + 1 := by omega
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h,Nat.add_sub_cancel,e,pow_succ,mul_assoc]
    · simp [List.getD_eq_getElem?_getD]

theorem fingerprint_append_padding {p : ℕ} (a : ZMod p) (X : List Leaf) (n : ℕ) :
    fR a (X ++ List.replicate n .hash) = ((fR a X).1+n,(fR a X).2*a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,fingerprint_append_one,ih]
    simp [fpEnc,pow_succ,mul_assoc,Nat.add_assoc]

theorem appendItem_correct {p : ℕ} (a : ZMod p) (X : List Leaf) (item : LeafItem) :
    appendItem a (fR a X) item = fR a (X++item.expand) := by
  cases item with
  | one x => exact (fingerprint_append_one a X x).symm
  | padding n => exact (fingerprint_append_padding a X n).symm

theorem pattern_register {p : ℕ} (a : ZMod p) (events : List (Option LeafItem)) (X : List Leaf) :
    events.foldl (patternStep a) (fR a X) = fR a (events.foldl suffixStep X) := by
  induction events generalizing X with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | none => simpa [patternStep,suffixStep,show fR a []=(0,0) from rfl] using ih []
    | some item => simp [patternStep,suffixStep,appendItem_correct,ih]

end ExactPatternStream.OnlineReport
end

/- Stage.CompletenessEnds -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

theorem top_cons (a : Level) (B : List Level) (h : B ≠ []) :
    lvl (a::B) (topIndex (a::B))=lvl B (topIndex B) := by
  cases B with
  | nil => contradiction
  | cons b bs => simp [lvl,topIndex,List.getD]

private theorem lemma92CompletenessEnds_stops_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hf : P.length ≤ fuel) : lemma92CompletenessEnds_Stops (buildFrom F fuel i w P AP T AT RP RT sP sT) := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P; rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,labels,List.getD] using
        (show 0=P.length-1 by simp only [labels,List.length_map] at h₁; omega)
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,List.getD,labels] using h₂
    · unfold lemma92CompletenessEnds_Stops
      rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      apply ih
      obtain ⟨hc,hspan,huv⟩ := trigger_parameters (labels P) h₁ h₂
      have h := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP huv
      simp only [labels,List.length_map] at hspan
      by_contra! hh
      have ht := Nat.mul_le_mul (by omega : 3≤ runLength (labels P) ((labels P).getD 1 default)+2) hh
      omega

theorem terminal_run (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi := by
  apply lemma92CompletenessEnds_stops_aux
  simp

end ExactPatternStream.CompletenessProof
end

/- Stage.ExpansionAlign -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

theorem expand_eq {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (hm : StrictMono ρ)
    {j : ℕ} (hj : j< S.length) :
    (expand S ρ z).getD (ρ j) z=S.getD j z := by
  have he : (List.range S.length).find? (fun i => ρ i == ρ j)=some j := by
    cases h : (List.range S.length).find? (fun i => ρ i == ρ j) with
    | none =>
      have hbad := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hbad
    | some k =>
      have htest := List.find?_some h
      change (ρ k == ρ j)=true at htest
      exact congrArg some (hm.injective (beq_iff_eq.mp htest))
  have hbound := hm hj
  simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hbound,he]

theorem expand_other {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (j : ℕ)
    (hn : ∀ i< S.length, ρ i≠j) : (expand S ρ z).getD j z=z := by
  have he : (List.range S.length).find? (fun i => ρ i == j)=none := by
    apply List.find?_eq_none.mpr
    intro k hk
    simp [hn k (List.mem_range.mp hk)]
  by_cases hj : j< ρ S.length <;>
    simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,he]

end ExactPatternStream.CompletenessProof
end

/- Stage.LeafPrefix -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split {α : Type*} (S : List α) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : α) (q : ℕ) (hq : q< S.length) :
    let H:=expand S r pad
    slice H (r q) (r (q+1)) =
      S[q] :: List.replicate (r (q+1)-r q-1) pad := by
  let H := expand S r pad
  have hspan : r q< r (q+1) := h (Nat.lt_succ_self q)
  have hmax : r (q+1) ≤ H.length := by simpa [H,expand] using h.monotone hq
  have hlen : (slice H (r q) (r (q+1))).length = r (q+1)-r q := by simp [slice]; omega
  change slice H (r q) (r (q+1)) = _
  have hlenR : (slice H (r q) (r (q+1))).length=(S[q] :: List.replicate (r (q+1)-r q-1) pad).length := by
    rw [hlen]; simp only [List.length_cons,List.length_replicate]; omega
  apply List.ext_getElem hlenR
  intro i hi _
  rw [hlen] at hi
  have hxi : r q+i< H.length := by omega
  cases i with
  | zero =>
    have he := expand_eq S r pad h hq
    simpa [H,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show r q< H.length by omega),
      List.getElem?_eq_getElem hq] using he
  | succ i =>
    have he := expand_other S r pad (r q+(i+1)) (by
      intro k _ hk
      have hl : q< k := h.lt_iff_lt.mp (by omega)
      have hu : k< q+1 := h.lt_iff_lt.mp (by omega)
      omega)
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hxi,H] using he

end ExactPatternStream.CompletenessProof
end

/- Stage.EndpointTransport -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

theorem expanded_width (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (hw : ∀ t∈S, t.leaves.length=w) : ∀ t∈expand S r (.padding i w), t.leaves.length=w := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
  · simp [ParseTree.leaves]

end ExactPatternStream.CompletenessProof
end

/- Stage.ForestGroups -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem grouped_width (F : GroupHash) (i : ℕ) (u v : Label) (c w : ℕ) (Z : List (Bool×ParseTree))
    (hw : ∀ z∈Z, z.2.leaves.length=w) :
    ∀ t∈chunks (parentNode F i u v c) Z (c+2), t.leaves.length=w*(c+2) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_range] at hj
  let g:=c+2
  have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  have hl : G.length=g := by
    simp only [G,slice,List.length_take,List.length_drop]
    rw [Nat.add_mul,one_mul] at *
    omega
  change (parentNode F i u v c G).leaves.length=_
  rw [parent_leaves,leavesOf,flat_length _ _ w]
  · rw [List.length_map,hl,Nat.mul_comm]
  · intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))

end ExactPatternStream.CompletenessProof
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem lemma92PadGeometry_slices_join {α : Type*} (S : List α) {p a e : ℕ} (hp : p ≤ a) (he : a ≤ e) :
    slice S p a ++ slice S a e = slice S p e := by
  unfold slice
  conv_rhs => rw [show e-p = (a-p)+(e-a) by omega, List.take_add, List.drop_drop]
  rw [show p+(a-p) = a by omega]

private theorem lemma92PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : lemma92PadGeometry_Valid S u v c p (a::xs)) : lemma92PadGeometry_Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem lemma92PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : lemma92PadGeometry_Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => lemma92PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private theorem lemma92PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (lemma92PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [lemma92PadGeometry_piece, lemma92PadGeometry_slice_len S ha]; omega

private theorem lemma92PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (lemma92PadGeometry_marks n).length = n := by simp [lemma92PadGeometry_marks]; omega

private theorem lemma92PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,lemma92PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (lemma92PadGeometry_valid_tail hv) he
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := lemma92PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (lemma92PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,lemma92PadGeometry_marks_len (show 0< Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := lemma92PadGeometry_loop_lengths S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem lemma92PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

private theorem lemma92PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : lemma92PadGeometry_Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ lemma92PadGeometry_Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := lemma92PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := lemma92PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := lemma92PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := lemma92PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, lemma92PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change lemma92PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, lemma92PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private theorem lemma92PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem lemma92PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : lemma92PadGeometry_Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := lemma92PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,lemma92PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert lemma92PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (lemma92PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := lemma92PadGeometry_valid_triggers S A u v c hne
  have hdiv := lemma92PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := lemma92PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]

private theorem lemma92PadGeometry_piece_original {α : Type*} (S : List α) (u v z : α) (c p a : ℕ)
    (hp : p≤ a) (hend : a+c+1≤ S.length) (word : slice S a (a+c+1)=List.replicate c u++[v]) :
    lemma92PadGeometry_piece S u v z c p a=slice S p (a+c+1)++List.replicate (padCount c (a-p)) z := by
  dsimp only [lemma92PadGeometry_piece]
  rw [lemma92PadGeometry_slice_len S (by omega : a≤ S.length),←lemma92PadGeometry_slices_join S hp (show a≤ a+c+1 by omega),word]
  simp [List.append_assoc]

private theorem lemma92PadGeometry_loop_copy {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (k : ℕ) (hp : p≤ k) (hk : k< S.length) :
    (padLoop S u c v z p xs).1.getD (k-p+padShift c k p xs) z = S.getD k z := by
  induction xs generalizing p with
  | nil =>
    have hidx : k-p<(slice S p S.length).length := by simp [slice]; omega
    simpa [padLoop,padShift,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      show k-p< S.length-p by omega,show p+(k-p)=k by omega]
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    let e:=a+c+1
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:= (padLoop S u c v z e xs).1
    have hs : Y=slice S p e++List.replicate (padCount c (a-p)) z := lemma92PadGeometry_piece_original S u v z c p a hpa hen hw
    have hl : Y.length=e-p+padCount c (a-p) := by rw [hs,List.length_append,lemma92PadGeometry_slice_len S hen,List.length_replicate]
    change (Y++R).getD (k-p+padShift c k p (a::xs)) z=_
    by_cases hek : e≤ k
    · rw [padShift,if_pos hek]
      have hpos : k-p+(padCount c (a-p)+padShift c k e xs)=Y.length+(k-e+padShift c k e xs) := by
        dsimp [e] at *; omega
      rw [hpos]
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ih e (lemma92PadGeometry_valid_tail hv) hek
    · rw [padShift,if_neg hek,Nat.add_zero,hs,List.append_assoc]
      have hi : k-p<(slice S p e).length := by rw [lemma92PadGeometry_slice_len S hen]; dsimp [e] at *; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk]
      simp [slice,show p+(k-p)=k by omega]

private theorem lemma92PadGeometry_loop_erase {α : Type*} [DecidableEq α] (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) :
    erase (padLoop S u c v z p xs).1 z=erase (slice S p S.length) z := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    change erase (lemma92PadGeometry_piece S u v z c p a++_) z=_
    rw [lemma92PadGeometry_piece_original S u v z c p a hpa hen hw,←lemma92PadGeometry_slices_join S (show p≤ a+c+1 by omega) hen]
    have hh:=ih (a+c+1) (lemma92PadGeometry_valid_tail hv)
    simpa [erase,List.filter_append,List.filter_replicate] using congrArg (erase (slice S p (a+c+1)) z ++ ·) hh

theorem copied_symbol {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c k : ℕ) (hne : u≠v) (hk : k< S.length) :
    (pad S A u c v z).1.getD (padRho S A u c v k) z=S.getD k z := by
  simpa only [pad,padRho,Nat.sub_zero] using lemma92PadGeometry_loop_copy S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) k (Nat.zero_le _) hk

theorem unpad_symbols {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c : ℕ) (hne : u≠v) (hz : z∉S) : erase (pad S A u c v z).1 z=S := by
  have hs : erase S z=S := List.filter_eq_self.mpr (fun y hy => by simpa using (show y≠z by rintro rfl; contradiction))
  simpa [pad,slice,hs] using lemma92PadGeometry_loop_erase S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne)

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

theorem groups_shape (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (hne : u≠v) (h : Shape w S A stack) :
    let G:=padGroup F i w u c v S A
    Shape (w*(c+2)) G.2.2.2.2.1 G.2.2.2.2.2.1 (G.2.2.2.2.2.2++stack) := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  let q:=Z.length/g
  let R:=tailNodes Z g
  let par:=parentNode F i u v c
  have hwH : ∀ t∈H, t.leaves.length=w := expanded_width S _ i w h.width
  obtain ⟨hC,hZ,_⟩ := payload_spec S A i w u c v hne
  change C.length=H.length+1 at hC
  change Z.length=H.length at hZ
  have hwZ : ∀ z∈Z, z.2.leaves.length=w := fun z hz => hwH _ (List.of_mem_zip hz).2
  change Shape (w*g) (chunks par Z g) (groupedBits C q g) (R++stack)
  constructor
  · simp [chunks,groupedBits,q]
  · intro j hj
    have hj' : j< q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0< g := by dsimp [g]; omega
    have hstart : j*g< Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j< q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g< C.length := by omega
    simp [Z,payload,C,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos]
  · intro j hj
    obtain ⟨t,hh,he⟩ := List.mem_map.mp hj
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    simp [par,parentNode,ParseTree.label] at he
  · exact grouped_width F i u v c w Z hwZ
  · have hlen : R.length=Z.length%g := by
      simp [R,tailNodes,slice,Nat.mod_eq_sub_div_mul]
    have hwr : (leavesOf R).length=R.length*w := flat_length _ _ _ (by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact hwZ _ (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    rw [leaves_append,List.length_append,hwr,hlen,Nat.mul_comm w g]
    have hmod := Nat.mod_lt Z.length (show 0< g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.CompletenessProof
end

/- Stage.RootShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem root_shapes (P T : List ℕ) :
    Shape 1 (.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true))
      (false::List.replicate (P.length+1) true) [] ∧
    Shape 1 (T.map (fun a => ParseTree.base (.sym a) true)) (List.replicate (T.length+1) true) [] := by
  constructor
  · constructor
    · simp
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons,List.length_map,Nat.add_lt_add_iff_right] at hj
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j< P.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · rfl
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; rfl
    · decide
  · constructor
    · simp
    · intro j hj
      simp only [List.length_map] at hj
      simp [nodeAnn,List.getD,show j< T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.CompletenessProof
end

/- Stage.ReachableShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

private theorem lemma92ReachableShape_all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : Shape w P A sP) (ht : Shape w T C sT) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, BothShapes L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L hL; simp only [buildFrom,List.mem_singleton] at hL; subst L; exact ⟨hp,ht⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hs
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hm
      · exact ⟨hp,ht⟩
      · have huv := (trigger_parameters (labels P) hl hs).2.2
        exact ih _ _ _ _ _ _ _ _ _ _ (groups_shape F i w _ _ _ P A sP huv hp)
          (groups_shape F i w _ _ _ T C sT huv ht) L hm

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact lemma92ReachableShape_all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.CompletenessProof
end

/- Stage.OnlineReportRun -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof

private theorem lemma92OnlineReportRun_run_prefix (s : List Label) (u : Label) :
    s.take ((s.takeWhile (·=u)).length)=List.replicate ((s.takeWhile (·=u)).length) u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases e : a=u
    · subst a; simp [List.replicate_succ,ih]
    · simp [e]

private theorem lemma92OnlineReportRun_all_runs (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sP sT : List ParseTree) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, lemma92OnlineReportRun_PrefixRun L := by
  have run : let s:=labels P; let u:=s.getD 1 default; let c:=runLength s u
      slice s 1 (c+1)=List.replicate c u := by
    dsimp [slice,runLength]
    apply lemma92OnlineReportRun_run_prefix
  induction fuel generalizing i w P A T C RP RT sP sT with
  | zero =>
    intro L h; rcases List.mem_singleton.mp h with rfl
    simp [lemma92OnlineReportRun_PrefixRun,lastLevel,slice]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with h₁ h₂
    · intro L h; rcases List.mem_singleton.mp h with rfl
      simp [lemma92OnlineReportRun_PrefixRun,lastLevel,slice]
    · intro L h; rcases List.mem_singleton.mp h with rfl
      exact run
    · intro L h
      rcases List.mem_cons.mp h with rfl|mem
      · exact run
      · apply ih _ _ _ _ _ _ _ _ _ _ _ L mem
        dsimp [slice,runLength]
        apply lemma92OnlineReportRun_run_prefix

theorem top_run_word (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    slice (labels L.P) 1 (L.c+1)=List.replicate L.c (terminalSymbol L) := by
  let B:=build F P T
  have ne : B≠[] := by apply ResidualProof.buildFrom_ne_nil
  have fit : topIndex B < B.length := by
    have := List.length_pos_iff.mpr ne; unfold topIndex; omega
  have mem : lvl B (topIndex B)∈B := by
    simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fit] using List.getElem_mem fit
  exact lemma92OnlineReportRun_all_runs F _ _ _ _ _ _ _ _ _ _ _ _ mem

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReport -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

theorem pattern_after_reset {p : ℕ} (a : ZMod p) (L : Level) (events : List (Option LeafItem))
    (spells : events.foldl suffixStep []=L.Res) :
    events.foldl (patternStep a) (0,0) = fR a L.Res := by
  simpa [spells,show fR a []=(0,0) from rfl] using pattern_register a events []

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTrace -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

mutual
  theorem expand_nodeItems : ∀ t : ParseTree, (nodeItems t).flatMap LeafItem.expand=t.leaves
    | .base _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .padding _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .node _ _ cs => expand_childItems cs
  theorem expand_childItems : ∀ ts : List (Bool × ParseTree),
      (childItems ts).flatMap LeafItem.expand=ParseTree.leavesChildren ts
    | [] => rfl
    | (_,t)::ts => by
      simp [childItems,ParseTree.leavesChildren,expand_nodeItems t,expand_childItems ts]
end

theorem expand_forest (S : List ParseTree) :
    (S.flatMap nodeItems).flatMap LeafItem.expand=leavesOf S := by
  induction S with
  | nil => rfl
  | cons t S ih =>
    simp [leavesOf] at ih ⊢
    simp [expand_nodeItems,ih]

private theorem lemma92OnlineReportTrace_suffix_items (xs : List LeafItem) (pre : List Leaf) :
    (xs.map some).foldl suffixStep pre=pre++xs.flatMap LeafItem.expand := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih => simp [suffixStep,ih,List.append_assoc]

theorem patternEvents_correct {p : ℕ} (a : ZMod p) (L : Level) :
    (patternEvents L).foldl (patternStep a) (0,0)=fR a L.Res := by
  apply pattern_after_reset
  have reset (ts : List ParseTree) :
      (ts.flatMap (fun t => (nodeItems t).map some ++ [none])).foldl suffixStep []=[] := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [suffixStep,ih]
  simp [patternEvents,reset,lemma92OnlineReportTrace_suffix_items,expand_forest,Level.Res]

end ExactPatternStream.OnlineReport
end

/- Stage.AnnotationPad -/
section
namespace ExactPatternStream.AnnotationProof

private theorem lemma92AnnotationPad_raw_block (S : List Label) (A : List Bool) (i c a : ℕ) (u v : Label)
    (h : Follows S A) (fresh : Label.marker i ∉ S) (fit : a+(c+2) ≤ S.length) :
    alphaGroup i u v c (slice S a (a+(c+2))) = decide (a+1 ∈ trigOcc S A u c v) := by
  let G := slice S a (a+(c+2))
  have len : G.length=c+2 := by simp [G,slice]; omega
  have last_ne : G.getD (c+1) default ≠ Label.marker i := by
    have hk : c+1< G.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
    intro eqn
    exact fresh (eqn ▸ List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hk)))
  have first : G.getD 0 default = S.getD a default := by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show a< S.length by omega),G,slice]
  have tail : G.drop 1 = slice S (a+1) (a+1+c+1) := by
    simp [G,slice,List.drop_take,List.drop_drop,Nat.add_assoc]; omega
  have prior := h (a+1) (by omega) (by omega)
  change alphaGroup i u v c G=_
  rw [alphaGroup, first, tail, ←show A.getD (a+1) false=alphaOf (S.getD a default) by simpa using prior]
  rw [decide_eq_false last_ne]
  simp [trigOcc,show a+1< S.length-c by omega]

private theorem lemma92AnnotationPad_raw_slice (S : List Label) (p e a b : ℕ) (hle : a+b ≤ e-p) :
    slice (slice S p e) a (a+b) = slice S (p+a) (p+a+b) := by
  simp only [slice,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

private theorem lemma92AnnotationPad_slice_left {α : Type*} (X Y : List α) (a b : ℕ) (h : a+b ≤ X.length) :
    slice (X++Y) a (a+b) = slice X a (a+b) := by
  simp only [slice,List.drop_append_of_le_length (show a≤ X.length by omega),Nat.add_sub_cancel_left,
    List.take_append_of_le_length (show b≤(X.drop a).length by simp; omega)]

private theorem lemma92AnnotationPad_slice_right {α : Type*} (X Y : List α) (a b : ℕ) (h : X.length≤ a) :
    slice (X++Y) a (a+b)=slice Y (a-X.length) (a-X.length+b) := by
  simp [slice,List.drop_append,List.drop_eq_nil_of_le h]

private theorem lemma92AnnotationPad_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hm := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hm
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ) := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact dvd_add (dvd_refl _) h
  exact_mod_cast hh

private theorem lemma92AnnotationPad_whole_gap {g a b : ℕ} (ha : g∣a) (hb : g∣b) (hlt : a< b) : a+g≤ b := by
  have := Nat.le_of_dvd (show 0< b-a by omega) (Nat.dvd_sub hb ha)
  omega

private theorem lemma92AnnotationPad_marks_len (n : ℕ) (hp : 0< n) : (lemma92AnnotationPad_marks n).length=n := by simp [lemma92AnnotationPad_marks]; omega

private theorem lemma92AnnotationPad_marks_at (n k : ℕ) (hk : k< n) : (lemma92AnnotationPad_marks n).getD k false=decide (k+1=n) := by
  by_cases h : k+1=n
  · subst n; simp [lemma92AnnotationPad_marks,List.getD]
  · have hl : k<(List.replicate (n-1) false).length := by simp; omega
    simp [lemma92AnnotationPad_marks,List.getD_eq_getElem?_getD,List.getElem?_append_left hl,h]

private theorem lemma92AnnotationPad_block_ending_marker (X : List Label) (i n b c : ℕ) (u v : Label)
    (h : b+(c+2)=X.length+n) (hn : 0< n) :
    alphaGroup i u v c (slice (X++List.replicate n (.marker i)) b (b+(c+2)))=true := by
  let W:=X++List.replicate n (Label.marker i)
  let G:=slice W b (b+(c+2))
  have hg : c+1< G.length := by simp [G,W,slice]; omega
  have hl : X.length≤ b+(c+1) := by omega
  have hx : G.getD (c+1) default=Label.marker i := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hg,Option.getD_some]
    simp only [G,W,slice,List.getElem_take,List.getElem_drop,List.getElem_append_right hl,List.getElem_replicate]
  change alphaGroup i u v c G=true
  rw [alphaGroup,hx]; simp

private theorem lemma92AnnotationPad_loop_blocks (S : List Label) (A : List Bool) (u v : Label) (i c : ℕ)
    (ann : Follows S A) (fresh : Label.marker i ∉ S)
    (xs : List ℕ) (p : ℕ)
    (sep : xs.Pairwise (fun a b => a+c+1≤ b))
    (rem : ∀ k, k∈xs ↔ p≤ k ∧ k∈trigOcc S A u c v) :
    let R:=padLoop S u c v (.marker i) p xs
    ∀ b, c+2∣b → b+(c+2)≤ R.1.length →
      R.2.getD (b+(c+1)) false = alphaGroup i u v c (slice R.1 b (b+(c+2))) := by
  induction xs generalizing p with
  | nil =>
    dsimp only
    intro b hb fit
    change b+(c+2) ≤ (slice S p S.length).length at fit
    have fit' : b+(c+2)≤ S.length-p := by simpa [slice] using fit
    have hraw:=lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by omega)
    have hno : p+b+1 ∉ trigOcc S A u c v := fun h =>
      List.not_mem_nil ((rem _).2 ⟨by omega,h⟩)
    change (List.replicate (slice S p S.length).length false).getD (b+(c+1)) false =
      alphaGroup i u v c (slice (slice S p S.length) b (b+(c+2)))
    rw [List.getD_replicate (h:=show b+(c+1)<(slice S p S.length).length by omega),
      lemma92AnnotationPad_raw_slice S p S.length b (c+2) fit',hraw,decide_eq_false hno]
  | cons x xs ih =>
    obtain ⟨px,xmem⟩:=(rem x).1 (.head _)
    obtain ⟨xb,xword,xact⟩ : x< S.length-c ∧ slice S x (x+c+1)=List.replicate c u++[v] ∧ A.getD x false=true := by
      simpa [trigOcc] using xmem
    let e:=x+c+1
    let g:=c+2
    let D:=slice S p e
    let n:=padCount c (x-p)
    let Y:=D++List.replicate n (.marker i)
    let R:=padLoop S u c v (.marker i) e xs
    have xl : (slice S p x).length=x-p := by simp [slice]; omega
    have dl : D.length=x-p+c+1 := by simp [D,e,slice]; omega
    have yl : Y.length=x-p+c+1+n := by simp [Y,dl]
    have yd : g∣Y.length := by rw [yl]; exact lemma92AnnotationPad_piece_dvd c (x-p)
    have yp : 0< Y.length := by omega
    have ng : n< g := by
      have hh:=Int.emod_lt_of_pos (1-((x-p:ℕ):ℤ)) (show (0:ℤ)< c+2 by omega)
      dsimp [n,g,padCount]; omega
    have xy : slice S p x ++ List.replicate c u ++ [v]=D := by
      rw [List.append_assoc,←xword]
      unfold D slice
      conv_rhs => rw [show e-p=(x-p)+(e-x) by dsimp [e]; omega,List.take_add,List.drop_drop]
      rw [show p+(x-p)=x by omega]
    have factor : padLoop S u c v (.marker i) p (x::xs) = (Y++R.1, lemma92AnnotationPad_marks Y.length++R.2) := by
      simp only [padLoop,xl,xy]
      rfl
    have sep' := List.pairwise_cons.mp sep
    have rem' : ∀ k, k∈xs ↔ e≤ k ∧ k∈trigOcc S A u c v := by
      intro k
      constructor
      · intro hk; exact ⟨sep'.1 _ hk,((rem _).1 (.tail _ hk)).2⟩
      · rintro ⟨h,hm⟩
        have hk := (rem k).2 ⟨by dsimp [e] at h; omega,hm⟩
        exact List.mem_cons.mp hk |>.resolve_left (by dsimp [e] at h; omega)
    dsimp only
    rw [factor]
    intro b hb fit
    change g∣b at hb
    change b+g≤(Y++R.1).length at fit
    change (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=alphaGroup i u v c (slice (Y++R.1) b (b+g))
    by_cases inPiece : b+g ≤ Y.length
    · rw [lemma92AnnotationPad_slice_left _ _ _ _ inPiece]
      have bitRange : b+(c+1)<(lemma92AnnotationPad_marks Y.length).length := by rw [lemma92AnnotationPad_marks_len _ yp]; dsimp [g] at inPiece; omega
      rw [show (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=(lemma92AnnotationPad_marks Y.length).getD (b+(c+1)) false by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left bitRange], lemma92AnnotationPad_marks_at _ _ (by simpa [lemma92AnnotationPad_marks_len _ yp] using bitRange)]
      by_cases last : b+g=Y.length
      · have be : b+(c+1)+1=Y.length := by dsimp [g] at last; omega
        rw [decide_eq_true be]
        by_cases hz : n=0
        · have eqY : Y=D := by simp [Y,hz]
          have rawFit : b+g≤ e-p := by dsimp [e]; omega
          rw [eqY,lemma92AnnotationPad_raw_slice S p e b g rawFit,lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by dsimp [g,e] at rawFit; omega)]
          have eqx : p+b+1=x := by dsimp [g] at last; omega
          simp [eqx,xmem]
        · exact (lemma92AnnotationPad_block_ending_marker D i n b c u v (by simpa [Y] using last) (by omega)).symm
      · have less : b+g< Y.length := by omega
        have gap:=lemma92AnnotationPad_whole_gap (dvd_add hb (dvd_refl g)) yd less
        have rawFit : b+g≤ D.length := by omega
        have fit' : b+g≤ e-p := by dsimp [e]; omega
        rw [show slice Y b (b+g)=slice D b (b+g) from lemma92AnnotationPad_slice_left D _ b g rawFit,
          lemma92AnnotationPad_raw_slice S p e b g fit', lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by dsimp [g,e] at fit'; omega)]
        have kx : p+b+1< x := by dsimp [g] at gap ng; omega
        have miss : p+b+1 ∉ trigOcc S A u c v := by
          intro hk
          rcases List.mem_cons.mp ((rem _).2 ⟨by omega,hk⟩) with he | ht
          · omega
          · have := sep'.1 _ ht; omega
        simp [miss,show b+(c+1)+1≠Y.length by dsimp [g] at less; omega]
    · have yb : Y.length≤ b := by
        have gap:=lemma92AnnotationPad_whole_gap yd (dvd_add hb (dvd_refl g)) (by omega)
        omega
      rw [lemma92AnnotationPad_slice_right Y R.1 b g yb]
      have bitAfter : (lemma92AnnotationPad_marks Y.length).length≤ b+(c+1) := by rw [lemma92AnnotationPad_marks_len _ yp]; omega
      have off : b+(c+1)-(lemma92AnnotationPad_marks Y.length).length=(b-Y.length)+(c+1) := by rw [lemma92AnnotationPad_marks_len _ yp]; omega
      rw [show (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=R.2.getD ((b-Y.length)+(c+1)) false by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right bitAfter,off]]
      have tailFit : (b-Y.length)+g≤ R.1.length := by
        simp only [List.length_append] at fit
        omega
      exact ih e sep'.2 rem' (b-Y.length) (Nat.dvd_sub hb yd) tailFit

theorem pad_block (S : List Label) (A : List Bool) (u v : Label) (i c b : ℕ)
    (distinct : u≠v) (ann : Follows S A) (fresh : Label.marker i ∉ S)
    (aligned : c+2∣b) (fit : b+(c+2)≤(pad S A u c v (.marker i)).1.length) :
    (pad S A u c v (.marker i)).2.getD (b+(c+2)) false =
      alphaGroup i u v c (slice (pad S A u c v (.marker i)).1 b (b+(c+2))) := by
  have sorted : (trigOcc S A u c v).Pairwise (·<·) := List.pairwise_lt_range.filter _
  have sep := sorted.imp_of_mem (fun hx hy hxy => ResidualProof.trigger_separation distinct hx hy hxy)
  exact lemma92AnnotationPad_loop_blocks S A u v i c ann fresh _ 0 sep (by simp) b aligned fit

end ExactPatternStream.AnnotationProof
end

/- Stage.PadCompare -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92PadCompare_card_other {A : Type*} [DecidableEq A] (W : List A) (z : A) :
    ((Finset.range W.length).filter (fun j => W.getD j z≠z)).card=(erase W z).length := by
  induction W with
  | nil => simp [erase]
  | cons a xs ih =>
    simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ'] at *
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    by_cases ha : a=z <;> simp [erase,List.filter_cons,ha,Nat.add_comm]

theorem pad_support {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) (j : ℕ)
    (hval : (pad S C u c v z).1.getD j z≠z) :
    ∃ k< S.length, padRho S C u c v k=j := by
  classical
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let M:=(Finset.range W.length).filter (fun i => W.getD i z≠z)
  have hr : StrictMono r := rho_strict ..
  have len : W.length=r S.length := (pad_sizes S C u v z c hne).1
  have hsub : (Finset.range S.length).image r⊆M := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    have he:=Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hr he).trans_eq len.symm),?_⟩
    have e:=copied_symbol S C u v z c k hne he
    change W.getD (r k) z=S.getD k z at e
    rw [e]; simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he] using
      (show S[k]≠z by rintro eqn; exact hz (eqn ▸ List.getElem_mem he))
  have hcard : M.card=S.length := (lemma92PadCompare_card_other W z).trans (congrArg List.length (unpad_symbols S C u v z c hne hz))
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [hcard,Finset.card_image_of_injective _ hr.injective,Finset.card_range])
  have hj : j< W.length := by
    by_contra! h
    change W.getD j z≠z at hval
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h] at hval
  have hm : j∈M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hval⟩
  rw [←he] at hm
  obtain ⟨k,hk,eqn⟩:=Finset.mem_image.mp hm
  exact ⟨k,Finset.mem_range.mp hk,eqn⟩

theorem padded_labels (S : List ParseTree) (C : List Bool) (u v : Label) (c i w : ℕ)
    (hne : u≠v) (hz : Label.marker i∉labels S) :
    labels (paddedNodes S C i w u c v)=(pad (labels S) C u c v (.marker i)).1 := by
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  let W:=(pad (labels S) C u c v (.marker i)).1
  have hr : StrictMono r := rho_strict ..
  have lh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have lw : W.length=r S.length := by simpa [labels,r,W] using (pad_sizes (labels S) C u v (.marker i) c hne).1
  change labels H=W
  apply List.ext_getElem (by simp [labels,lh,lw])
  intro j hj hy
  have hj' : j< H.length := by simpa [labels] using hj
  by_cases hit : ∃ k< S.length, r k=j
  · obtain ⟨k,hk,rfl⟩:=hit
    have hsym:=copied_symbol (labels S) C u v (.marker i) c k hne (by simpa [labels] using hk)
    have htree:=expand_eq S r (.padding i w) hr hk
    change H.getD (r k) (.padding i w)=S.getD k (.padding i w) at htree
    change W.getD (r k) (.marker i)=(labels S).getD k (.marker i) at hsym
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hk,
      Option.getD_some] at htree
    simpa [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy,
      List.getElem?_eq_getElem hk,htree] using hsym.symm
  · have other:=expand_other S r (.padding i w) j (fun k hk eqn => hit ⟨k,hk,eqn⟩)
    change H.getD j (.padding i w)=.padding i w at other
    have hsym : W.getD j (.marker i)=.marker i := by
      by_contra hn
      obtain ⟨k,hk,he⟩:=pad_support (labels S) C u v (.marker i) c hne hz j hn
      exact hit ⟨k,by simpa [labels] using hk,he⟩
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] at other
    simpa [labels,other,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy] using hsym.symm

end ExactPatternStream.SoundProof
end

/- Stage.ActiveTrigger -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92ActiveTrigger_run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := lemma92ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c< X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1< s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1< z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

end ExactPatternStream.CompletenessProof
end

/- Stage.PatternBoundary -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤ P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1< Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.SoundProof
end

/- Stage.LeafDeterminesLabel -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem parent_at (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w j : ℕ) (hne : u≠v)
    (hj : j<(padGroup F i w u c v S C).2.2.2.2.1.length) :
    let G:=padGroup F i w u c v S C
    let g:=c+2
    let H:=paddedNodes S C i w u c v
    let groupNodes:=slice H (j*g) ((j+1)*g)
    G.2.2.2.2.1[j].leaves=leavesOf groupNodes ∧
      G.2.2.2.2.1[j].label=
        (let r:=F i u v c (labels groupNodes); Label.node r.1 r.2.1 r.2.2) := by
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let g:=c+2
  let f:=parentNode F i u v c
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  let zs:=slice Z (j*g) ((j+1)*g)
  have hm : zs.map Prod.snd=slice H (j*g) ((j+1)*g) := by simp [zs,slice,←hz]
  have hb : (chunks f Z g)[j]=f zs := by simp [chunks,zs]
  dsimp only
  change (chunks f Z g)[j].leaves=_ ∧ (chunks f Z g)[j].label=_
  rw [hb]
  constructor
  · exact (parent_leaves F i u v c zs).trans (congrArg leavesOf hm)
  · have hl : zs.map (fun x => x.2.label)=labels (slice H (j*g) ((j+1)*g)) := by
      rw [←hm]; simp [labels,List.map_map,Function.comp_def]
    exact congrArg (fun xs => let out:=F i u v c xs; Label.node out.1 out.2.1 out.2.2) hl

end ExactPatternStream.SoundProof
end

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

private theorem lemma92Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1< topIndex (L::B)) : j< topIndex B := by
  simp [topIndex] at *; omega

private theorem lemma92Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply lemma92Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (lemma92Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  lemma92Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.SoundProof
end

/- Stage.AnnotationLevels -/
section
namespace ExactPatternStream.AnnotationProof
open SoundProof CompletenessProof

theorem group_follows {σ m : ℕ} (ω : Seeds σ m) (S : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (distinct : u≠v)
    (fresh : Label.marker i ∉ labels S) (ann : Follows (labels S) A) :
    let G:=padGroup (seededF ω) i w u c v S A
    Follows (labels G.2.2.2.2.1) G.2.2.2.2.2.1 := by
  let F:=seededF ω
  let G:=padGroup F i w u c v S A
  let Z:=payload S A i w u c v
  let g:=c+2
  let H:=paddedNodes S A i w u c v
  let D:=pad (labels S) A u c v (.marker i)
  have ph : labels H=D.1 := padded_labels S A u v c i w distinct fresh
  change Follows (labels G.2.2.2.2.1) G.2.2.2.2.2.1
  intro x hx fit
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
  have jq : j< G.2.2.2.2.1.length := by simpa [labels] using fit
  have q : j< Z.length/g := by
    change j<(chunks _ Z g).length at jq
    simpa only [chunks,List.length_map,List.length_range] using jq
  have size : Z.length=D.1.length := by
    rw [←ph,show (labels H).length=H.length by simp [labels]]
    exact (payload_spec S A i w u c v distinct).2.1
  have full : j*g+g≤ D.1.length := by
    rw [←size,←Nat.succ_mul]
    exact (Nat.mul_le_mul_right g q).trans (Nat.div_mul_le_self Z.length g)
  have pos := (parent_at F S A u v c i w j distinct jq).2
  let N:=slice H (j*g) ((j+1)*g)
  have lab : labels N=slice D.1 (j*g) (j*g+g) := by
    simp [N,slice,←ph,labels,Nat.succ_mul]
  change (groupedBits D.2 (Z.length/g) g).getD (j+1) false =
    alphaOf ((labels G.2.2.2.2.1).getD (j+1-1) default)
  have getb : (groupedBits D.2 (Z.length/g) g).getD (j+1) false = D.2.getD ((j+1)*g) false := by
    simp [groupedBits,List.getD_eq_getElem?_getD,show j+1< Z.length/g+1 by omega]
  have getl : (labels G.2.2.2.2.1).getD (j+1-1) default=G.2.2.2.2.1[j].label := by
    simp [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem jq]
  rw [getb,getl,pos]
  change D.2.getD ((j+1)*g) false=alphaGroup i u v c (labels N)
  rw [lab,Nat.succ_mul]
  exact pad_block _ _ u v i c (j*g) distinct ann fresh (dvd_mul_left _ _) full

private theorem lemma92AnnotationLevels_root_annotations (F : GroupHash) (P T : List ℕ) :
    let L:=lvl (build F P T) 0
    Follows (labels L.P) L.AP ∧ Follows (labels L.T) L.AT := by
  let P0:=ParseTree.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true)
  let T0:=T.map (fun a => ParseTree.base (.sym a) true)
  let L:=lvl (build F P T) 0
  have core : Core L 1 P0 T0 (false::List.replicate (P.length+1) true)
      (List.replicate (T.length+1) true) [] [] := by
    unfold L build
    rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl
  change Follows (labels L.P) L.AP ∧ Follows (labels L.T) L.AT
  rw [core.pat,core.pbits,core.txt,core.tbits]
  constructor
  · intro x pos fit
    cases x with
    | zero => omega
    | succ j =>
      have hb : j< P.length+1 := by simpa [P0,labels] using fit
      cases j with
      | zero => simp [P0,labels,ParseTree.label,alphaOf,List.getD]
      | succ j =>
        simp [P0,labels,ParseTree.label,List.getD_eq_getElem?_getD,hb,alphaOf]
  · intro x pos fit
    have hb : x≤ T.length := by simpa [T0,labels] using fit
    simp [T0,labels,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show x-1< T.length by omega),
      show x< T.length+1 by omega,alphaOf]

theorem level_follows {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) :
    let B:=seededBuild P T ω
    ∀ i ≤ topIndex B, Follows (labels (lvl B i).P) (lvl B i).AP ∧ Follows (labels (lvl B i).T) (lvl B i).AT := by
  let B:=seededBuild P T ω
  dsimp only
  intro i
  induction i with
  | zero => intro _; exact lemma92AnnotationLevels_root_annotations (seededF ω) (rawStr P) (rawStr T)
  | succ i ih =>
    intro fit
    change i+1≤ topIndex B at fit
    have hi : i< topIndex B := by omega
    let L:=lvl B i
    let D:=lvl B (i+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) i hi
    change Adjacent (seededF ω) L D at adj
    have sh:=reachable_shape (seededF ω) (rawStr P) (rawStr T) i hi.le
    obtain ⟨pa,ta⟩:=ih hi.le
    change Follows (labels D.P) D.AP ∧ Follows (labels D.T) D.AT
    rw [adj.next.pat,adj.next.pbits,adj.next.txt,adj.next.tbits]
    exact ⟨group_follows ω L.P L.AP L.u L.v L.c L.i L.w adj.distinct (sh.1.noMarkers _) pa,
      group_follows ω L.T L.AT L.u L.v L.c L.i L.w adj.distinct (sh.2.noMarkers _) ta⟩

end ExactPatternStream.AnnotationProof
end

/- Stage.OnlineGroup -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

namespace LevelEvent

@[simp] theorem leaves_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap leaf? = x::xs.filterMap leaf? := rfl
@[simp] theorem leaves_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap leaf? = xs.filterMap leaf? := rfl
@[simp] theorem done_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap done? = xs.filterMap done? := rfl
@[simp] theorem done_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap done? = a::xs.filterMap done? := rfl
end LevelEvent

theorem groupFeed_append (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (P X : List (LevelEvent L α)) :
    let p := groupFeed c init step finish r d P
    let x := groupFeed c init step finish p.2.1 p.2.2 X
    groupFeed c init step finish r d (P++X) = (p.1++x.1,x.2) := by
  induction P generalizing r d with
  | nil => simp [groupFeed]
  | cons e P ih =>
    cases e with
    | leaf a => simp [groupFeed,ih]
    | done a => cases r <;> simp [groupFeed,ih]

theorem groupFeed_leaves (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (es : List (LevelEvent L α)) :
    (groupFeed c init step finish r d es).1.filterMap LevelEvent.leaf? =
      es.filterMap LevelEvent.leaf? := by
  induction es generalizing r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => simp [groupFeed, LevelEvent.leaf?, ih]
    | done a => cases r <;> simp [groupFeed, LevelEvent.leaf?, ih]

theorem groupFeed_completions (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (es : List (LevelEvent L α)) :
    let p := groupFeed c init step finish r d es
    (p.1.filterMap LevelEvent.done?, p.2) =
      groupLabels c init step finish r d (es.filterMap LevelEvent.done?) := by
  induction es generalizing r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => simpa [groupFeed,LevelEvent.done?] using ih r d
    | done a =>
      cases r with
      | succ r => simpa [groupFeed,groupLabels,LevelEvent.done?] using ih r (step d a)
      | zero =>
        have h := ih (c+1) init
        simp only [groupFeed,groupLabels,List.filterMap_cons,LevelEvent.done?]
        rw [←h]

private theorem lemma92OnlineGroup_group_quiet (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (X T : List α) (len : X.length≤ r) :
    groupLabels c init step finish r d (X++T) =
      groupLabels c init step finish (r-X.length) (X.foldl step d) T := by
  induction X generalizing r d with
  | nil => simp
  | cons a X ih =>
    cases r with
    | zero => simp at len
    | succ r =>
      simp only [List.cons_append,groupLabels,List.length_cons,List.foldl_cons,Nat.succ_sub_succ]
      apply ih
      simpa using len

private theorem lemma92OnlineGroup_group_full (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (X T : List α) (len : X.length=c+2) :
    groupLabels c init step finish (c+1) init (X++T) =
      let tail := groupLabels c init step finish (c+1) init T
      (finish (X.foldl step init)::tail.1,tail.2) := by
  induction X using List.reverseRecOn with
  | nil => simp at len
  | append_singleton X a =>
    have hx : X.length=c+1 := by simp at len; omega
    rw [List.append_assoc,lemma92OnlineGroup_group_quiet _ _ _ _ _ _ X _ (by omega)]
    simp [hx,groupLabels]

private theorem lemma92OnlineGroup_group_cover (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (cs : List (List α)) (R : List α) (full : ∀ X∈cs, X.length=c+2) (short : R.length< c+2) :
    groupLabels c init step finish (c+1) init (cs.flatten++R) =
      (cs.map (fun X => finish (X.foldl step init)), c+1-R.length, R.foldl step init) := by
  induction cs with
  | nil =>
    have h := lemma92OnlineGroup_group_quiet c init step finish (c+1) init R [] (by omega)
    simpa [groupLabels] using h
  | cons X cs ih =>
    rw [List.flatten_cons,List.append_assoc,lemma92OnlineGroup_group_full _ _ _ _ _ _ (full X (.head _)),
      ih (fun Y hY => full Y (.tail _ hY))]
    rfl

theorem groupLabels_exact (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β) (S : List α) :
    let g := c+2
    let R := slice S ((S.length/g)*g) S.length
    groupLabels c init step finish (c+1) init S =
      (chunks (fun X => finish (X.foldl step init)) S g,c+1-R.length,R.foldl step init) := by
  let g := c+2
  let cs := chunks id S g
  let R := slice S ((S.length/g)*g) S.length
  have cover : cs.flatten++R=S := chunk_cover S g
  have hg : 0< g := by dsimp [g]; omega
  have fit := Nat.div_mul_le_self S.length g
  have rlen : R.length = S.length%g := by
    simp [R,slice,Nat.mod_eq_sub_div_mul]
  have short : R.length< c+2 := by rw [rlen]; exact Nat.mod_lt _ hg
  have full : ∀ X∈cs, X.length=c+2 := by
    intro X h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have endLe : (i+1)*g≤ S.length :=
      (Nat.mul_le_mul_right g (List.mem_range.mp hi)).trans fit
    simp [slice,Nat.add_mul,g] at * <;> omega
  have e := lemma92OnlineGroup_group_cover c init step finish cs R full short
  rw [cover] at e
  simpa [cs,R,g,chunks,List.map_map,Function.comp_def] using e

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

private theorem lemma92OnlineTrace_forward_leaves (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (xs : List L) (es : List (LevelEvent L α)) (r : ℕ) (d : δ) :
    groupFeed c init step finish r d (xs.map LevelEvent.leaf ++ es) =
      let out := groupFeed c init step finish r d es
      (xs.map LevelEvent.leaf ++ out.1,out.2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [groupFeed,ih]

private theorem lemma92OnlineTrace_quiet_nodes (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (xs : List (TraceNode L α)) (es : List (LevelEvent L α)) (r : ℕ) (d : δ) (fit : xs.length≤ r) :
    groupFeed c init step finish r d (xs.flatMap nodeEvents ++ es) =
      let out := groupFeed c init step finish (r-xs.length) ((xs.map Prod.snd).foldl step d) es
      ((xs.flatMap Prod.fst).map LevelEvent.leaf ++ out.1,out.2) := by
  induction xs generalizing r d with
  | nil => simp
  | cons n xs ih =>
    cases r with
    | zero => simp at fit
    | succ r =>
      simp only [List.flatMap_cons,nodeEvents,List.append_assoc,List.singleton_append,
        List.length_cons,Nat.succ_sub_succ,List.map_cons,List.foldl_cons,List.map_append]
      rw [lemma92OnlineTrace_forward_leaves]
      simp only [List.cons_append,groupFeed]
      rw [ih r (step d n.2) (by simpa using fit)]

private theorem lemma92OnlineTrace_full_nodes (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (xs : List (TraceNode L α)) (es : List (LevelEvent L α)) (fit : xs.length=c+2) :
    groupFeed c init step finish (c+1) init (xs.flatMap nodeEvents ++ es) =
      let out := groupFeed c init step finish (c+1) init es
      (nodeEvents (groupedNode init step finish xs) ++ out.1,out.2) := by
  induction xs using List.reverseRecOn with
  | nil => simp at fit
  | append_singleton xs n =>
    have hx : xs.length=c+1 := by simp at fit; omega
    simp only [List.flatMap_append,List.flatMap_singleton,List.append_assoc]
    rw [lemma92OnlineTrace_quiet_nodes c init step finish xs _ _ _ hx.le]
    simp only [hx,Nat.sub_self,nodeEvents,List.append_assoc,List.singleton_append]
    rw [lemma92OnlineTrace_forward_leaves]
    simp [groupFeed,groupedNode,List.flatMap_append,List.map_append,List.foldl_append,List.append_assoc]

private theorem lemma92OnlineTrace_trace_cover (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (cs : List (List (TraceNode L α))) (R : List (TraceNode L α)) (ys : List L)
    (full : ∀ X∈cs, X.length=c+2) (short : R.length< c+2) :
    (groupFeed c init step finish (c+1) init (levelTrace (cs.flatten++R) ys)).1 =
      levelTrace (cs.map (groupedNode init step finish)) (R.flatMap Prod.fst++ys) := by
  induction cs with
  | nil =>
    simp only [List.flatten_nil,List.nil_append,List.map_nil,levelTrace,List.flatMap_nil]
    rw [lemma92OnlineTrace_quiet_nodes _ _ _ _ _ _ _ _ (by omega)]
    have he := lemma92OnlineTrace_forward_leaves c init step finish ys ([] : List (LevelEvent L α))
      (c+1-R.length) ((R.map Prod.snd).foldl step init)
    simp [groupFeed] at he
    rw [he]
    simp
  | cons X cs ih =>
    change (groupFeed _ _ _ _ _ _ (((X++cs.flatten)++R).flatMap nodeEvents++_)).1=_
    simp only [List.flatMap_append,List.append_assoc]
    rw [lemma92OnlineTrace_full_nodes _ _ _ _ _ _ (full X (.head _))]
    have ht := ih (fun Y hY => full Y (.tail _ hY))
    simp only [levelTrace,List.flatMap_append,List.append_assoc] at ht
    simp [levelTrace,List.append_assoc,ht]

theorem groupTrace_exact (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (nodes : List (TraceNode L α)) (trailing : List L) :
    let g:=c+2
    let R:=slice nodes ((nodes.length/g)*g) nodes.length
    (groupFeed c init step finish (c+1) init (levelTrace nodes trailing)).1 =
      levelTrace (chunks (groupedNode init step finish) nodes g) (R.flatMap Prod.fst++trailing) := by
  let g:=c+2
  let cs:=chunks id nodes g
  let R:=slice nodes ((nodes.length/g)*g) nodes.length
  have cover : cs.flatten++R=nodes := chunk_cover nodes g
  have hg : 0< g := by dsimp [g]; omega
  have fit := Nat.div_mul_le_self nodes.length g
  have short : R.length< c+2 := by
    have len : R.length=nodes.length%g := by simp [R,slice,Nat.mod_eq_sub_div_mul]
    rw [len]; exact Nat.mod_lt _ hg
  have full : ∀ X∈cs,X.length=c+2 := by
    intro X h
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
    have e := (Nat.mul_le_mul_right g (List.mem_range.mp hi)).trans fit
    simp [slice,Nat.add_mul,g] at * <;> omega
  have h:=lemma92OnlineTrace_trace_cover c init step finish cs R trailing full short
  rw [cover] at h
  simpa [cs,g,R,chunks,List.map_map,Function.comp_def] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstAndErasure -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92FirstAndErasure_fixed_before (r : ℕ→ℕ) (hr : StrictMono r) {k g : ℕ} (hf : r g=g) (hk : k≤ g) :
    r k=k := by
  have h:=hr.add_le_nat (g-k) k
  rw [Nat.sub_add_cancel hk,hf] at h
  have hlow : k≤ r k := hr.le_apply
  omega

theorem first_payload (F : GroupHash) (S : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) (hg : c+2≤ S.length) (hf : padRho (labels S) C u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S C
    G.2.2.2.2.1.head?.map ParseTree.leaves=some (leavesOf (S.take (c+2))) := by
  let g:=c+2
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let r:=padRho (labels S) C u c v
  change g≤ S.length at hg
  have hr : StrictMono r := rho_strict ..
  have hH : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hf
  have hmax := hr.monotone hg
  rw [hf,←hH] at hmax
  have hzg : g≤ Z.length := by simpa [←hz] using hmax
  have qpos : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hzg)
  have inherit : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hmax,Nat.min_eq_left hg])
    intro k hk _
    have hkg : k< g := (List.length_take_le ..).trans_lt' hk
    have hks : k< S.length := hkg.trans_le hg
    have hkh : k< H.length := hkg.trans_le hmax
    have e:=expand_eq S r (.padding i w) hr hks
    rw [lemma92FirstAndErasure_fixed_before r hr hf hkg.le] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hks,List.getElem?_eq_getElem hkh] using e
  have hmap : (Z.take g).map Prod.snd=S.take g := by rw [List.map_take,hz,inherit]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.leaves)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using qpos),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero,parent_leaves,hmap]
  rfl

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

end ExactPatternStream.SoundProof
end

/- Stage.OnlineReportPattern -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

private theorem lemma92OnlineReportPattern_fixed_stays (g u v : Label) (c : ℕ) (tail : List Label) :
    tail.foldl probeRead (.fixed g u c v)=.fixed g u c v := by
  induction tail with
  | nil => rfl
  | cons x xs ih => simpa [probeRead] using ih

private theorem lemma92OnlineReportPattern_count_copies (g u : Label) (n c : ℕ) :
    (List.replicate n u).foldl probeRead (.counting g u c)=.counting g u (c+n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,probeRead,ih,Nat.add_comm,Nat.add_left_comm]

theorem probe_run (g u : Label) (c : ℕ) (pos : 0< c) :
    ([g]++List.replicate c u).foldl probeRead .first=.counting g u c := by
  cases c with
  | zero => omega
  | succ n =>
    simp [List.replicate_succ,probeRead,lemma92OnlineReportPattern_count_copies,Nat.add_comm]

theorem probe_group (g u v : Label) (c : ℕ) (pos : 0< c) (diff : u≠v) (tail : List Label) :
    (([g]++List.replicate c u)++v::tail).foldl probeRead .first=.fixed g u c v := by
  rw [List.foldl_append,probe_run _ _ _ pos]
  simp [probeRead,Ne.symm diff,lemma92OnlineReportPattern_fixed_stays]

theorem probe_nonfinal (s : List Label) (h₁ : s.length≠1)
    (h₂ : runLength s (s.getD 1 default)≠s.length-1) :
    let g:=s.getD 0 default; let u:=s.getD 1 default; let c:=runLength s u
    let v:=s.getD (c+1) default
    s.take (c+2)=([g]++List.replicate c u)++[v] ∧
    s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v) := by
  let g:=s.getD 0 default
  let u:=s.getD 1 default
  let c:=runLength s u
  let v:=s.getD (c+1) default
  obtain ⟨pos,span,diff⟩ := ResidualProof.trigger_parameters s h₁ h₂
  change 1≤ c at pos
  change c+2 ≤ s.length at span
  change u≠v at diff
  have word := run_word s u c rfl span
  have head : s.take 1=[g] := by
    cases s with
    | nil => simp at span
    | cons x xs => rfl
  have pre : s.take (c+2)=([g]++List.replicate c u)++[v] := by
    calc
      _ = s.take 1 ++ slice s 1 (c+2) := by
        simpa [slice,show c+2-1=c+1 by omega,show 1+(c+1)=c+2 by omega] using
          (List.take_add (l:=s) (i:=1) (j:=c+1))
      _ = _ := by rw [head,word]; simp [v]
  change _ ∧ s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v)
  refine ⟨pre,?_,?_⟩
  · conv_lhs => rw [←List.take_append_drop (c+2) s,pre]
    simpa only [List.append_assoc,List.singleton_append] using probe_group g u v c pos diff (s.drop (c+2))
  · rw [pre,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,triggerRead,if_neg (Ne.symm diff)]

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportFirst -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof SoundProof ResidualProof

theorem first_parent_hash (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (i w c : ℕ) (hne : u≠v) (fit : c+2≤ S.length)
    (fix : padRho (labels S) A u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S A
    let r:=F i u v c ((labels S).take (c+2))
    G.2.2.2.2.1.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) := by
  let g:=c+2
  let Z:=payload S A i w u c v
  let H:=paddedNodes S A i w u c v
  let r:=padRho (labels S) A u c v
  change g≤ S.length at fit
  have strict : StrictMono r := rho_strict ..
  have size : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have nodes : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
  change r g=g at fix
  have wide := strict.monotone fit
  rw [fix,←size] at wide
  have zlen : g≤ Z.length := by simpa [←nodes] using wide
  have full : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using zlen)
  have inherited : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left wide,Nat.min_eq_left fit])
    intro k bound _
    have kg : k< g := (List.length_take_le ..).trans_lt' bound
    have ks := kg.trans_le fit
    have kh := kg.trans_le wide
    have e:=expand_eq S r (.padding i w) strict ks
    have gap:=strict.add_le_nat (g-k) k
    rw [Nat.sub_add_cancel kg.le,fix] at gap
    have lower : k≤ r k := strict.le_apply
    rw [show r k=k by omega] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ks,List.getElem?_eq_getElem kh] using e
  have labels_eq : (Z.take g).map (fun z => z.2.label)=(labels S).take g := by
    calc
      _ = ((Z.map Prod.snd).take g).map ParseTree.label := by simp [List.map_map,Function.comp_def]
      _ = _ := by rw [nodes,inherited]; simp [labels]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.label)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using full),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero]
  exact congrArg (fun xs => let z:=F i u v c xs; some (Label.node z.1 z.2.1 z.2.2)) labels_eq

theorem probe_terminal (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B); let s:=labels L.P
    s.foldl probeRead .first =
      if s=[] then .first else if L.c=0 then .symbol (s.getD 0 default)
      else .counting (s.getD 0 default) (terminalSymbol L) L.c := by
  let B:=build F P T
  let L:=lvl B (topIndex B)
  let s:=labels L.P
  have word : slice s 1 (L.c+1)=List.replicate L.c (terminalSymbol L) := top_run_word F P T
  have size : L.c=s.length-1 := by
    have hr : L.c=L.mi := terminal_run F P T
    simpa only [s,labels,List.length_map,Level.mi] using hr
  change s.foldl probeRead .first=if s=[] then .first else if L.c=0 then .symbol (s.getD 0 default)
    else .counting (s.getD 0 default) (terminalSymbol L) L.c
  cases h : s with
  | nil => simp
  | cons g xs =>
    have len : L.c=xs.length := by simpa [h] using size
    have rest : xs=List.replicate L.c (terminalSymbol L) := by
      simpa [h,slice,len] using word
    by_cases empty : L.c=0
    · have xsNil : xs=[] := List.length_eq_zero_iff.mp (len.symm.trans empty)
      subst xs
      simp [empty,probeRead,s,List.getD_eq_getElem?_getD]
    · have hh := probe_run g (terminalSymbol L) L.c (by omega)
      have eqn : g::xs=[g]++List.replicate L.c (terminalSymbol L) := by rw [rest]; rfl
      simp only [List.cons_ne_nil,if_false,if_neg empty]
      change (g::xs).foldl probeRead .first=.counting g (terminalSymbol L) L.c
      rw [eqn]
      exact hh

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTraining -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

private theorem lemma92OnlineReportTraining_probes_from (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sp st : List ParseTree) :
    let B:=buildFrom F fuel i w P A T C RP RT sp st
    ∀ j< topIndex B, Discovered (lvl B j) := by
  dsimp only
  induction fuel generalizing i w P A T C RP RT sp st with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · let s:=labels P; let u:=s.getD 1 default; let c:=runLength s u
      let v:=s.getD (c+1) default; let g:=s.getD 0 default
      obtain ⟨pos,_,diff⟩:=trigger_parameters (labels P) hl hs
      obtain ⟨pre,fixed,reg⟩:=probe_nonfinal (labels P) hl hs
      intro j h; cases j with
      | zero =>
        change 0< c ∧ s.take (c+2)=_ ∧ (s.take (c+2)).foldl probeRead .first=_ ∧ _ ∧ _
        refine ⟨pos,pre,?_,fixed,reg⟩
        rw [pre]
        exact probe_group g u v c pos diff []
      | succ j =>
        apply ih
        simp [topIndex] at h ⊢
        omega

theorem discovered_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Discovered (lvl (build F P T) j) := lemma92OnlineReportTraining_probes_from F _ _ _ _ _ _ _ _ _ _ _ j hj

theorem promotion_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
    let g:=(labels L.P).getD 0 default
    let z:=F L.i L.u L.v L.c (([g]++List.replicate L.c L.u)++[L.v])
    Discovered L ∧ D.P.head?.map ParseTree.label=some (.node z.1 z.2.1 z.2.2) ∧
      D.P.head?.map ParseTree.leaves=some (leavesOf (L.P.take L.g)) := by
  let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
  have h : Adjacent F L D := adjacent F P T j hj
  have probe : Discovered L := discovered_at_level F P T j hj
  have hash:=first_parent_hash F L.P L.AP L.u L.v L.i L.w L.c h.distinct h.span h.first
  have leaves:=first_payload F L.P L.AP L.i L.w L.c L.u L.v h.distinct h.span h.first
  refine ⟨probe,?_,?_⟩
  · rw [h.next.pat]
    let mk (xs : List Label) := let z:=F L.i L.u L.v L.c xs; some (Label.node z.1 z.2.1 z.2.2)
    exact hash.trans (congrArg mk probe.2.1)
  · rw [h.next.pat]; exact leaves

private theorem lemma92OnlineReportTraining_spelled_append (xs ys : List (Option LeafItem)) :
    spelled (xs++ys)=spelled xs++spelled ys := by simp [spelled]

private theorem lemma92OnlineReportTraining_spell_nodes (ts : List ParseTree) : spelled (completionsOf ts)=leavesOf ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change spelled (((nodeItems t).map some++[none])++completionsOf ts)=_
    rw [lemma92OnlineReportTraining_spelled_append,ih]
    simp [spelled,expand_nodeItems,leavesOf]

private theorem lemma92OnlineReportTraining_prefix_tail_nodes {t : ParseTree} (ts : List ParseTree) (g : ℕ) (hg : 0< g) (ht : t∈ts.head?) :
    t.leaves ++ leavesOf ((ts.take g).drop 1)=leavesOf (ts.take g) := by
  cases ts with
  | nil => simp at ht
  | cons x xs =>
    have e : x=t := Option.some.inj ht
    subst x; cases g with
    | zero => omega
    | succ g => rfl

theorem training_prefix_spells (F : GroupHash) (P T : List ℕ) (j : ℕ)
    (hj : j≤ topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j
    L.P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j)) := by
  let B:=build F P T
  change j≤ topIndex B at hj
  change (lvl B j).P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j))
  induction j with
  | zero =>
    unfold B build; rw [buildFrom]; dsimp only
    split_ifs <;> rfl
  | succ j ih =>
    have smaller : j< topIndex B := by omega
    obtain ⟨_,_,head⟩:=promotion_at_level F P T j smaller
    have old:=ih smaller.le
    let L:=lvl B j
    change L.P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j)) at old
    change (lvl B (j+1)).P.head?.map ParseTree.leaves=some _ 
    rw [head]
    have len : 0< L.g := by simp [Level.g]
    cases e : L.P.head? with
    | none => simp [e] at old
    | some t =>
      have v : t.leaves=[Leaf.guard]++spelled (trainingPrefix B j) := by simpa [e] using old
      have join:=lemma92OnlineReportTraining_prefix_tail_nodes L.P L.g len (show t∈L.P.head? from e)
      rw [v] at join
      simp only [trainingPrefix,lemma92OnlineReportTraining_spelled_append,promotionPhase,lemma92OnlineReportTraining_spell_nodes]
      change some (leavesOf (L.P.take L.g))=some ([Leaf.guard]++(spelled (trainingPrefix B j)++
        (leavesOf ((L.P.take L.g).drop 1)++[])))
      simp only [List.append_nil,←List.append_assoc]
      exact congrArg some join.symm

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportLearn -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

private theorem lemma92OnlineReportLearn_fixed_absorbs (q : Probe) (xs : List Label) (h : q.locked=true) :
    xs.foldl probeRead q=q := by
  cases q <;> simp [Probe.locked] at h
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [probeRead] using ih

private theorem lemma92OnlineReportLearn_scan_prefix {Item : Type*} (q : Probe) (pre rest : List (LevelEvent Item Label))
    (waiting : ((pre.filterMap LevelEvent.done?).foldl probeRead q).locked=false) :
    discoverEvents q (pre++rest)=discoverEvents ((pre.filterMap LevelEvent.done?).foldl probeRead q) rest := by
  induction pre generalizing q with
  | nil => rfl
  | cons e pre ih =>
    cases e with
    | leaf x => simpa [discoverEvents,LevelEvent.done?] using ih q waiting
    | done x =>
      have no : (probeRead q x).locked=false := by
        by_contra! hk
        have locked : (probeRead q x).locked=true := by cases h : (probeRead q x).locked <;> simp_all
        change ((pre.filterMap LevelEvent.done?).foldl probeRead (probeRead q x)).locked=false at waiting
        rw [lemma92OnlineReportLearn_fixed_absorbs _ _ locked,locked] at waiting
        contradiction
      simpa [discoverEvents,LevelEvent.done?,no] using ih (probeRead q x) waiting

theorem discover_unlocked {Item : Type*} (q : Probe) (es : List (LevelEvent Item Label))
    (h : ((es.filterMap LevelEvent.done?).foldl probeRead q).locked=false) :
    discoverEvents q es=(((es.filterMap LevelEvent.done?).foldl probeRead q),none) := by
  simpa [discoverEvents] using lemma92OnlineReportLearn_scan_prefix q es [] h

private theorem lemma92OnlineReportLearn_frame_done {Item : Type*} (frames : List (TraceNode Item Label)) :
    (frames.flatMap nodeEvents).filterMap LevelEvent.done?=frames.map Prod.snd := by
  induction frames with
  | nil => rfl
  | cons n ns ih => simp [nodeEvents,LevelEvent.done?,ih]

theorem skip_items {Item : Type*} (q : Probe) (items : List Item) (rest : List (LevelEvent Item Label)) :
    discoverEvents q (items.map LevelEvent.leaf++rest)=discoverEvents q rest := by
  induction items with | nil => rfl | cons x xs ih => simpa [discoverEvents] using ih

theorem discover_first_group {Item : Type*} (g u v : Label) (c : ℕ) (pos : 0< c) (diff : u≠v)
    (pre : List (TraceNode Item Label)) (lastItems : List Item) (rest : List (LevelEvent Item Label))
    (word : pre.map Prod.snd=[g]++List.replicate c u) :
    discoverEvents .first (pre.flatMap nodeEvents++(lastItems.map LevelEvent.leaf++(.done v::rest))) =
      (.fixed g u c v,some rest) := by
  have state : ((pre.flatMap nodeEvents).filterMap LevelEvent.done?).foldl probeRead .first=.counting g u c := by
    rw [lemma92OnlineReportLearn_frame_done,word,probe_run g u c pos]
  rw [lemma92OnlineReportLearn_scan_prefix _ _ _ (by rw [state]; rfl),state,skip_items]
  simp [discoverEvents,probeRead,Ne.symm diff,Probe.locked]

private theorem lemma92OnlineReportLearn_trace_cut {Item : Type*} (nodes : List (TraceNode Item Label)) (tail : List Item)
    (j : ℕ) (hj : j< nodes.length) :
    levelTrace nodes tail=(nodes.take j).flatMap nodeEvents ++
      (nodes[j].1.map LevelEvent.leaf ++ .done nodes[j].2 :: levelTrace (nodes.drop (j+1)) tail) := by
  have split : nodes=(nodes.take j)++nodes[j]::nodes.drop (j+1) := by
    rw [List.getElem_cons_drop,List.take_append_drop]
  calc
    _ = levelTrace ((nodes.take j)++nodes[j]::nodes.drop (j+1)) tail := congrArg (fun ns=> levelTrace ns tail) split
    _ = _ := by simp only [levelTrace,List.flatMap_append,List.flatMap_cons,nodeEvents,List.append_assoc,
      List.nil_append,List.cons_append]

theorem discover_reachable (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j; let s:=labels L.P
    let frames:=L.P.map (fun t=>(nodeItems t,t.label))
    let tail:=L.stackP.flatMap nodeItems
    discoverEvents .first (levelTrace frames tail) =
      (.fixed (s.getD 0 default) L.u L.c L.v,some (levelTrace (frames.drop L.g) tail)) := by
  let B:=build F P T; let L:=lvl B j; let s:=labels L.P
  let fs:=L.P.map (fun t=>(nodeItems t,t.label))
  let tail:=L.stackP.flatMap nodeItems; let k:=L.c+1; let g:=s.getD 0 default
  have probe : Discovered L:=discovered_at_level F P T j hj
  have pos : 0< L.c:=probe.1
  have pre : s.take (k+1)=([g]++List.replicate L.c L.u)++[L.v] := probe.2.1
  have adj : Adjacent F L (lvl B (j+1)):=adjacent F P T j hj
  have fit : k< fs.length := by
    have span : L.c+2≤ L.P.length:=adj.span
    simp only [fs,List.length_map,k]; omega
  have mapEq : fs.map Prod.snd=s := by simp [fs,s,labels,List.map_map,Function.comp_def]
  have split : (fs.take (k+1)).map Prod.snd=(fs.take k).map Prod.snd++[fs[k].2] := by
    rw [List.take_succ_eq_append_getElem fit,List.map_append,List.map_singleton]
  rw [List.map_take,mapEq,pre] at split
  have last : L.v=fs[k].2 := by
    have e:=congrArg List.getLast? split
    simp only [List.getLast?_concat] at e
    exact Option.some.inj e
  have pref : (fs.take k).map Prod.snd=[g]++List.replicate L.c L.u := by
    rw [last] at split
    exact (List.append_cancel_right split).symm
  change discoverEvents .first (levelTrace fs tail)=(_,some (levelTrace (fs.drop (k+1)) tail))
  rw [lemma92OnlineReportLearn_trace_cut fs tail k fit,←last]
  exact discover_first_group g L.u L.v L.c pos adj.distinct _ _ _ pref

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportDigest -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

theorem discoverDigest_probe {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es : List (LevelEvent LeafItem Label)) :
    ((discoverDigest a q d es).1.1,(discoverDigest a q d es).2)=discoverEvents q es := by
  induction es generalizing q d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _
    | done x =>
      simp only [discoverDigest,discoverEvents]
      split <;> simp_all

theorem discoverDigest_cleared {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es rest : List (LevelEvent LeafItem Label)) (h : (discoverDigest a q d es).2=some rest) :
    (discoverDigest a q d es).1.2=(0,0) := by
  induction es generalizing q d with
  | nil => contradiction
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _ h
    | done x =>
      simp only [discoverDigest] at h ⊢
      split at * <;> simp_all

theorem discoverDigest_end {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es : List (LevelEvent LeafItem Label)) (h : (discoverDigest a q d es).2=none) :
    (discoverDigest a q d es).1 =
      ((es.filterMap LevelEvent.done?).foldl probeRead q,
       (es.map LevelEvent.leaf?).foldl (patternStep a) d) := by
  induction es generalizing q d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _ h
    | done x =>
      simp only [discoverDigest] at h ⊢
      split at * <;> simp_all [LevelEvent.leaf?,patternStep]

end ExactPatternStream.OnlineReport
end

/- Stage.OnlinePad -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

variable {α : Type*}

private theorem lemma92OnlinePad_residue_cast (c : ℕ) (z : ℤ) :
    ((padResidue c z).val : ℤ) = z % ((c:ℤ)+2) := by
  unfold padResidue
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by omega)

private theorem lemma92OnlinePad_residue_tick (c : ℕ) (z : ℤ) :
    padResidue c ((padResidue c z).val - (1:ℤ)) = padResidue c (z-1) := by
  apply Fin.ext
  rw [lemma92OnlinePad_residue_cast]
  simp [padResidue]

private theorem lemma92OnlinePad_quiet (c : ℕ) (marker : α) (hit : ℕ → Bool) (X rest : List α)
    (i : ℕ) (z : ℤ) (off : ∀ j, i ≤ j → j < i+X.length → hit j = false) :
    padSignals c marker hit i (padResidue c z) (X++rest) =
      lemma92OnlinePad_cat (X,List.replicate X.length false)
        (padSignals c marker hit (i+X.length) (padResidue c (z-X.length)) rest) := by
  induction X generalizing i z with
  | nil => simp [lemma92OnlinePad_cat]
  | cons a X ih =>
    have ho := off i le_rfl (by simp)
    simp only [List.cons_append, List.length_cons, padSignals, ho, padEmit, Bool.false_eq_true,
      ↓reduceIte, lemma92OnlinePad_residue_tick]
    rw [ih (i+1) (z-1) (by intro j h hj; apply off j <;> simp_all <;> omega)]
    rw [show i+1+X.length = i+(X.length+1) by omega,
        show z-1-↑X.length=z-↑(X.length+1) by push_cast; omega]
    simp [lemma92OnlinePad_cat,List.replicate_succ]

private theorem lemma92OnlinePad_residue_at_hit (c l : ℕ) :
    (padResidue c (-1-((l+c:ℕ):ℤ))).val = padCount c l := by
  unfold padResidue padCount
  rw [show -1-((l+c:ℕ):ℤ) = (1-(l:ℤ))-((c:ℤ)+2) by push_cast; omega]
  simp

private theorem lemma92OnlinePad_join_drop (S : List α) {i j : ℕ} (h : i≤ j) :
    slice S i j ++ S.drop j = S.drop i := by
  unfold slice
  simpa [List.drop_drop, show i+(j-i)=j by omega] using List.take_append_drop (j-i) (S.drop i)

private theorem lemma92OnlinePad_signals_loop (S : List α) (u v marker : α) (c prev : ℕ) (starts : List ℕ)
    (hit : ℕ → Bool)
    (sep : starts.Pairwise (fun x y => x+c+1≤ y))
    (ok : ∀ x∈starts, prev≤ x ∧ x+c+1≤ S.length ∧
      slice S x (x+c+1) = List.replicate c u ++ [v])
    (flags : ∀ j, prev≤ j → j< S.length → (hit j = true ↔ ∃ x∈starts, x+c=j)) :
    padSignals c marker hit prev (padResidue c (-1)) (S.drop prev) =
      padLoop S u c v marker prev starts := by
  induction starts generalizing prev with
  | nil =>
    have hq := lemma92OnlinePad_quiet c marker hit (S.drop prev) [] prev (-1) (by
      intro j hlo hhi
      have hb : j< S.length := by simp at hhi; omega
      simpa using (flags j hlo hb))
    have top : slice S prev S.length=S.drop prev := by
      unfold slice; apply List.take_of_length_le; simp
    simpa [lemma92OnlinePad_cat, padSignals, padLoop, top] using hq
  | cons x xs ih =>
    obtain ⟨lo,hi,word⟩ := ok x (.head _)
    obtain ⟨next,ord⟩ := List.pairwise_cons.mp sep
    let X := slice S prev x
    let W := X ++ List.replicate c u
    have lenX : X.length = x-prev := by simp [X,slice]; omega
    have lenW : W.length = x-prev+c := by simp [W,lenX]
    have split : S.drop prev = W ++ v :: S.drop (x+c+1) := by
      rw [←lemma92OnlinePad_join_drop S lo, ←lemma92OnlinePad_join_drop S (show x≤ x+c+1 by omega), word]
      simp [W,X,List.append_assoc]
    have off : ∀ j, prev≤ j → j< prev+W.length → hit j = false := by
      intro j lower upper
      simp only [lenW] at upper
      apply Bool.eq_false_iff.mpr
      intro on
      obtain ⟨y,mem,ey⟩ := (flags j lower (by omega)).mp on
      rcases List.mem_cons.mp mem with h|h
      · omega
      · have := next y h; omega
    have endidx : prev+W.length = x+c := by omega
    have on : hit (x+c)=true := (flags _ (by omega) (by omega)).mpr ⟨x,.head _,rfl⟩
    have tail := ih (x+c+1) ord (by
      intro y mem; exact ⟨next y mem,(ok y (.tail _ mem)).2⟩) (by
      intro j lower upper; rw [flags j (by omega) upper]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨y,h,hy⟩; rcases h with h|h
        · omega
        · exact ⟨y,h,hy⟩
      · rintro ⟨y,h,hy⟩; exact ⟨y,Or.inr h,hy⟩)
    rw [split, lemma92OnlinePad_quiet _ _ _ _ _ _ _ off, endidx, padSignals, on]
    simp only [padEmit, ↓reduceIte, tail]
    have count : (padResidue c (-1-↑W.length)).val = padCount c X.length := by
      rw [show W.length=X.length+c by simp [W],lemma92OnlinePad_residue_at_hit]
    rw [count]
    simp [padLoop,lemma92OnlinePad_cat,W,X,List.append_assoc,Nat.add_assoc]
    rw [←List.append_assoc,List.replicate_append_replicate]
    congr 2
    omega

theorem padSignals_eq_pad [DecidableEq α] (S : List α) (A : List Bool) (u v marker : α) (c : ℕ)
    (hne : u ≠ v) (hit : ℕ → Bool)
    (flags : ∀ j< S.length, hit j = true ↔ ∃ x∈trigOcc S A u c v, x+c=j) :
    let p := padSignals c marker hit 0 (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  have ord : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have loop := lemma92OnlinePad_signals_loop S u v marker c 0 _ hit
    (ord.imp_of_mem (fun hx hy hxy => ResidualProof.trigger_separation hne hx hy hxy))
    (by intro x hx; simp [trigOcc] at hx; exact ⟨Nat.zero_le _,by omega,hx.2.1⟩)
    (fun j _ => flags j)
  simp only [List.drop_zero] at loop
  simp [pad,loop]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePadReader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

private theorem lemma92OnlinePadReader_slice_prefix (P R : List Label) {x j : ℕ} (h₁ : x≤ j) (h₂ : j≤ P.length) :
    slice (P++R) x j = slice P x j := by
  simp [slice, List.drop_append_of_le_length (show x≤ P.length by omega),
    List.take_append_of_le_length (show j-x ≤ (P.drop x).length by simp; omega)]

private theorem lemma92OnlinePadReader_active_prefix (P R : List Label) (A : List Bool) (u v : Label) (c x : ℕ)
    (fit : x+c+1≤ P.length) :
    x ∈ trigOcc (P++R) A u c v ↔ x ∈ trigOcc P A u c v := by
  have h₁ : x< P.length-c := by omega
  have h₂ : x< P.length+R.length-c := by omega
  simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq,List.length_append,
    lemma92OnlinePadReader_slice_prefix P R (by omega : x≤ x+c+1) fit,h₁,h₂]

private theorem lemma92OnlinePadReader_fullHits_iff (S : List Label) (A : List Bool) (u v : Label) (c j : ℕ) :
    lemma92OnlinePadReader_fullHits S A u v c j = true ↔ ∃ x ∈ trigOcc S A u c v, x+c=j := by simp [lemma92OnlinePadReader_fullHits]

private theorem lemma92OnlinePadReader_reader_signals (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (first : Bool) (P X : List Label) (r : Fin (c+2)) (whole : S=P++X)
    (ann : ∀ j ≤ S.length, A.getD j false = boundary first (S.take j)) :
    readPadded u v marker c (P.foldl (triggerRead u c) (triggerStart c first)) r X =
      padSignals c marker (lemma92OnlinePadReader_fullHits S A u v c) P.length r X := by
  induction X generalizing P r with
  | nil => rfl
  | cons a xs ih =>
    have decomp : S=(P++[a])++xs := by simp [whole,List.append_assoc]
    have e : triggerHit u v c (P.foldl (triggerRead u c) (triggerStart c first)) a =
        lemma92OnlinePadReader_fullHits S A u v c P.length := by
      apply Bool.eq_iff_iff.mpr
      rw [trigger_online P A u v a c first (by
        intro j hj
        rw [ann j (by simp [whole]; omega),whole,List.take_append_of_le_length hj]),
        lemma92OnlinePadReader_fullHits_iff]
      constructor
      · rintro ⟨x,hx,ex⟩
        rw [decomp]
        exact ⟨x,(lemma92OnlinePadReader_active_prefix (P++[a]) xs A u v c x (by simp; omega)).mpr hx,ex⟩
      · rintro ⟨x,hx,ex⟩
        rw [decomp] at hx
        exact ⟨x,(lemma92OnlinePadReader_active_prefix (P++[a]) xs A u v c x (by simp; omega)).mp hx,ex⟩
    simp only [padSignals,readPadded,e]
    have tail_eq := ih (P++[a]) (padEmit c marker a (lemma92OnlinePadReader_fullHits S A u v c P.length) r).2 decomp
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,
      List.length_nil,zero_add] at tail_eq
    rw [tail_eq]
    rfl

theorem readPadded_eq_pad (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (first : Bool) (hne : u≠v)
    (ann : ∀ j ≤ S.length, A.getD j false = boundary first (S.take j)) :
    let p := readPadded u v marker c (triggerStart c first) (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  have e := lemma92OnlinePadReader_reader_signals S A u v marker c first [] S (padResidue c (-1)) (by simp) ann
  simp only [List.foldl_nil, List.length_nil] at e
  dsimp only
  rw [e]
  exact padSignals_eq_pad S A u v marker c hne _ (fun j _ => lemma92OnlinePadReader_fullHits_iff S A u v c j)

theorem readPadded_of_following (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (hne : u≠v)
    (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default)) :
    let p := readPadded u v marker c (triggerStart c (A.getD 0 false)) (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  apply readPadded_eq_pad _ _ _ _ _ _ _ hne
  intro j hj
  cases j with
  | zero => simp [boundary]
  | succ j =>
    rw [follows (j+1) (by omega) hj]
    simp [boundary,List.getLast?_take,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j< S.length)]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineForward -/
section
namespace ExactPatternStream.ImplementationProof

variable {L : Type*}

private theorem lemma92OnlineForward_markerEvents_labels (item : L) (marker : Label) (n : ℕ) :
    ((markerEvents item marker n).filterMap LevelEvent.done?).map Prod.fst =
      List.replicate n marker := by
  induction n <;> simp [markerEvents,LevelEvent.done?,List.replicate_succ, *]

private theorem lemma92OnlineForward_markerEvents_bits (item : L) (marker : Label) (n : ℕ) :
    ((markerEvents item marker (n+1)).filterMap LevelEvent.done?).map Prod.snd =
      List.replicate n false ++ [true] := by
  induction n with
  | zero => simp [markerEvents,LevelEvent.done?]
  | succ n ih =>
    change false :: ((markerEvents item marker (n+1)).filterMap LevelEvent.done?).map Prod.snd = _
    rw [ih,List.replicate_succ]; rfl

private theorem lemma92OnlineForward_packet_correct (item : L) (marker a : Label) (c : ℕ) (r : Fin (c+2)) (hit : Bool) :
    let cs := (padPacket item marker a hit r.val).filterMap LevelEvent.done?
    (cs.map Prod.fst,cs.map Prod.snd)=(padEmit c marker a hit r).1 := by
  cases hit with
  | false => simp [padPacket,padEmit,LevelEvent.done?]
  | true =>
    simp only [padPacket,padEmit,↓reduceIte,List.filterMap_cons,LevelEvent.done?,
      List.map_cons,lemma92OnlineForward_markerEvents_labels]
    cases he : r.val with
    | zero => simp [markerEvents]
    | succ n => simp [lemma92OnlineForward_markerEvents_bits,List.replicate_succ]

theorem padForward_completions (u v marker : Label) (c : ℕ) (item : L)
    (q : TriggerState c) (r : Fin (c+2)) (es : List (LevelEvent L Label)) :
    let cs := (padForward u v marker c item q r es).filterMap LevelEvent.done?
    (cs.map Prod.fst,cs.map Prod.snd)=readPadded u v marker c q r (es.filterMap LevelEvent.done?) := by
  induction es generalizing q r with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => simpa [padForward,LevelEvent.done?] using ih q r
    | done a =>
      have p := lemma92OnlineForward_packet_correct item marker a c r (triggerHit u v c q a)
      have t := ih (triggerRead u c q a) (padEmit c marker a (triggerHit u v c q a) r).2
      simp only [padForward,List.filterMap_append,List.map_append,List.filterMap_cons,LevelEvent.done?,
        readPadded]
      exact Prod.ext (congrArg₂ (· ++ ·) (congrArg Prod.fst p) (congrArg Prod.fst t))
        (congrArg₂ (· ++ ·) (congrArg Prod.snd p) (congrArg Prod.snd t))

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePadTrace -/
section
namespace ExactPatternStream.ImplementationProof

variable {L α : Type*}

private theorem lemma92OnlinePadTrace_leaves_commute (u v marker : Label) (c : ℕ) (item : L) (q : TriggerState c)
    (r : Fin (c+2)) (xs : List L) (es : List (LevelEvent L Label)) :
    padForward u v marker c item q r (xs.map LevelEvent.leaf ++ es) =
      xs.map LevelEvent.leaf ++ padForward u v marker c item q r es := by
  induction xs <;> simp [padForward, *]

private theorem lemma92OnlinePadTrace_markers_trace (item : L) (marker : Label) (n : ℕ) :
    (markerNodes item marker n).flatMap nodeEvents=markerEvents item marker n := by
  induction n <;> simp [markerNodes,markerEvents,nodeEvents, *]

private theorem lemma92OnlinePadTrace_packet_trace (item : L) (marker : Label) (n : TraceNode L Label) (hit : Bool) (k : ℕ) :
    (packetNodes item marker n hit k).flatMap nodeEvents =
      n.1.map LevelEvent.leaf ++ padPacket item marker n.2 hit k := by
  cases hit <;> simp [packetNodes,nodeEvents,padPacket,lemma92OnlinePadTrace_markers_trace,List.append_assoc]

theorem padTrace_exact (u v marker : Label) (c : ℕ) (item : L) (q : TriggerState c) (r : Fin (c+2))
    (nodes : List (TraceNode L Label)) (trailing : List L) :
    padForward u v marker c item q r (levelTrace nodes trailing) =
      levelTrace (paddedTraceNodes u v marker c item q r nodes) trailing := by
  induction nodes generalizing q r with
  | nil =>
    simpa [levelTrace,paddedTraceNodes,padForward] using lemma92OnlinePadTrace_leaves_commute u v marker c item q r trailing []
  | cons n ns ih =>
    simp only [paddedTraceNodes,levelTrace,List.flatMap_cons,List.flatMap_append,List.append_assoc,
      lemma92OnlinePadTrace_packet_trace,nodeEvents,List.singleton_append]
    rw [lemma92OnlinePadTrace_leaves_commute]
    simp only [List.cons_append,padForward]
    have h:=ih (triggerRead u c q n.2) (padEmit c marker n.2 (triggerHit u v c q n.2) r).2
    simpa [levelTrace,List.append_assoc] using h

@[simp] theorem trace_completions (nodes : List (TraceNode L α)) (trailing : List L) :
    (levelTrace nodes trailing).filterMap LevelEvent.done?=nodes.map Prod.snd := by
  have onlyLeaves (ys : List L) : (ys.map (LevelEvent.leaf (α:=α))).filterMap LevelEvent.done?=[] := by
    induction ys <;> simp [*]
  induction nodes with
  | nil => simp [levelTrace,onlyLeaves]
  | cons n ns ih =>
    have e : (nodeEvents n).filterMap LevelEvent.done?=[n.2] := by
      simp [nodeEvents,onlyLeaves,List.filterMap_append]
    simpa [levelTrace,List.append_assoc,List.filterMap_append,e] using congrArg (n.2 :: ·) ih

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternTerminal -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

private theorem lemma92OnlinePatternTerminal_trace_options (ts : List ParseTree) (xs : List LeafItem) :
    (levelTrace (ts.map (fun t=>(nodeItems t,t.label))) xs).map LevelEvent.leaf? =
      completionsOf ts ++ xs.map some := by
  induction ts with
  | nil => simp [levelTrace,completionsOf,LevelEvent.leaf?,List.map_map,Function.comp_def]
  | cons t ts ih =>
    have e : levelTrace ((t::ts).map (fun t=>(nodeItems t,t.label))) xs=
        nodeEvents (nodeItems t,t.label)++levelTrace (ts.map (fun t=>(nodeItems t,t.label))) xs := by
      simp [levelTrace,List.append_assoc]
    rw [e,List.map_append,ih]
    simp [completionsOf,nodeEvents,LevelEvent.leaf?,List.map_map,Function.comp_def,List.append_assoc]

private theorem lemma92OnlinePatternTerminal_tail_residual {p : ℕ} (a : ZMod p) (L : Level) (head : ParseTree)
    (xs : List ParseTree) (hn : L.P=head::xs) :
    ((patternTail L).map LevelEvent.leaf?).foldl (patternStep a) (0,0)=fR a L.Res := by
  have full:=patternEvents_correct a L
  rw [patternTail,lemma92OnlinePatternTerminal_trace_options]
  rw [patternEvents,hn] at full
  simpa [hn,completionsOf,patternStep] using full

theorem discover_terminal {p : ℕ} (a : ZMod p) (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    let out:=discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)
    out.2=none ∧ out.1.2=fR a L.Res ∧
      out.1.1=(if L.c=0 then .symbol (patternHead L) else .counting (patternHead L) (terminalSymbol L) L.c) := by
  let B:=build F P T; let L:=lvl B (topIndex B)
  have hh:=training_prefix_spells F P T (topIndex B) le_rfl
  have non : L.P≠[] := by
    intro e
    change L.P.head?.map ParseTree.leaves=_ at hh
    simp [e] at hh
  obtain ⟨t,ts,e⟩:=List.exists_cons_of_ne_nil non
  let es:=patternTail L; let q:=Probe.symbol (patternHead L)
  have pc:=probe_terminal F P T
  have hhead : patternHead L=t.label := by simp [patternHead,labels,e,List.getD_eq_getElem?_getD]
  have fc : (es.filterMap LevelEvent.done?).foldl probeRead q=
      (if L.c=0 then .symbol (patternHead L) else .counting (patternHead L) (terminalSymbol L) L.c) := by
    change (labels L.P).foldl probeRead .first=_ at pc
    rw [show labels L.P=t.label::labels ts by simp [e,labels]] at pc
    simp only [List.cons_ne_nil,if_false,List.foldl_cons,probeRead] at pc
    change ((levelTrace _ _).filterMap LevelEvent.done?).foldl probeRead q=_
    rw [trace_completions]
    simpa [q,hhead,e,labels,List.map_map,Function.comp_def,List.getD_eq_getElem?_getD] using pc
  have unlocked : ((es.filterMap LevelEvent.done?).foldl probeRead q).locked=false := by
    rw [fc]; split <;> rfl
  have done:=discoverDigest_probe a q (0,0) es
  rw [discover_unlocked q es unlocked] at done
  have no:=congrArg Prod.snd done
  have fin:=discoverDigest_end a q (0,0) es no
  exact ⟨no,(congrArg Prod.snd fin).trans (lemma92OnlinePatternTerminal_tail_residual a L t ts e),(congrArg Prod.fst fin).trans fc⟩

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineGroupBits -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α δ β : Type*}

private theorem lemma92OnlineGroupBits_fold_groupBits (step : δ → α → δ) (init : δ) (first : Bool)
    (X : List (α×Bool)) :
    X.foldl (groupBitStep step) (init,first) =
      ((X.map Prod.fst).foldl step init,(X.getLast?.map Prod.snd).getD first) := by
  induction X using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp [List.foldl_append,groupBitStep,ih]

private theorem lemma92OnlineGroupBits_fullbit (S : List (α×Bool)) (g i : ℕ) (hg : 0< g)
    (hi : (i+1)*g≤ S.length) (first : Bool) :
    ((slice S (i*g) ((i+1)*g)).getLast?.map Prod.snd).getD false =
      (first::S.map Prod.snd).getD ((i+1)*g) false := by
  have he : (i+1)*g=i*g+g := by ring
  have pos : 0<(i+1)*g := by omega
  have len : (slice S (i*g) ((i+1)*g)).length=g := by simp [slice,he]; omega
  have hidx : g-1<(slice S (i*g) ((i+1)*g)).length := by omega
  have hidx' : (i+1)*g-1<(S.map Prod.snd).length := by simp; omega
  have next : (first::S.map Prod.snd).getD ((i+1)*g) false =
      (S.map Prod.snd).getD ((i+1)*g-1) false := by
    generalize (i+1)*g=k at pos ⊢
    cases k <;> simp_all
  rw [next,List.getLast?_eq_getElem?,len,List.getElem?_eq_getElem hidx]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx',slice,he,
    show i*g+(g-1)=i*g+g-1 by omega,List.getElem?_eq_getElem (by omega : i*g+g-1 < S.length)]

theorem groupLabels_eq_group (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (S : List (α×Bool)) (first : Bool) :
    let F := fun X : List α => finish (X.foldl step init)
    let p := groupLabels c (init,false) (groupBitStep step)
      (fun d => (finish d.1,d.2)) (c+1) (init,false) S
    let G := group (S.map Prod.fst) (first::S.map Prod.snd) c F
    p.1.map Prod.fst = G.1 ∧ first::p.1.map Prod.snd = G.2.1 ∧
      p.2.2.1 = G.2.2.foldl step init := by
  let g:=c+2
  let q:=S.length/g
  have hg : 0< g := by dsimp [g]; omega
  have fit (i : ℕ) (h : i< q) : (i+1)*g≤ S.length :=
    (Nat.mul_le_mul_right g h).trans (Nat.div_mul_le_self _ _)
  have smap (i j : ℕ) : (slice S i j).map Prod.fst=slice (S.map Prod.fst) i j := by
    simp [slice,List.map_take,List.map_drop]
  rw [groupLabels_exact]
  dsimp only
  simp only [group,chunks,List.length_map,List.map_map,Function.comp_apply,
    lemma92OnlineGroupBits_fold_groupBits,Prod.fst,Prod.snd]
  refine ⟨?_,?_,?_⟩
  · apply List.map_congr_left
    intro i _; simp [Function.comp_def,smap]
  · rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Nat.zero_mul,List.getD_cons_zero,List.cons.injEq,true_and]
    apply List.map_congr_left
    intro i hi
    exact lemma92OnlineGroupBits_fullbit S g i hg (fit i (List.mem_range.mp hi)) first
  · rw [smap]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineLevel -/
section
namespace ExactPatternStream.ImplementationProof

variable {L δ β : Type*}

theorem runLevel_exact (u v marker : Label) (c : ℕ) (item : L)
    (init : δ) (step : δ → Label → δ) (finish : δ → β) (es : List (LevelEvent L Label))
    (A : List Bool) (hne : u≠v)
    (follows : ∀ j, 1≤ j → j≤(es.filterMap LevelEvent.done?).length →
      A.getD j false=alphaOf ((es.filterMap LevelEvent.done?).getD (j-1) default)) :
    let S := es.filterMap LevelEvent.done?
    let p := pad S A u c v marker
    let G := group p.1 p.2 c (fun X => finish (X.foldl step init))
    let e := runLevel u v marker c item (A.getD 0 false) init step finish es
    let done := e.1.filterMap LevelEvent.done?
    done.map Prod.fst=G.1 ∧ false::done.map Prod.snd=G.2.1 ∧ e.2.2.1=G.2.2.foldl step init ∧
      e.1.filterMap LevelEvent.leaf? =
        (padForward u v marker c item (triggerStart c (A.getD 0 false)) (padResidue c (-1)) es).filterMap
          LevelEvent.leaf? := by
  let first := A.getD 0 false
  let ps := padForward u v marker c item (triggerStart c first) (padResidue c (-1)) es
  let cs := ps.filterMap LevelEvent.done?
  let S := es.filterMap LevelEvent.done?
  have pe : (cs.map Prod.fst,false::cs.map Prod.snd)=pad S A u c v marker := by
    have ce := padForward_completions u v marker c item (triggerStart c first) (padResidue c (-1)) es
    have eqn := readPadded_of_following S A u v marker c hne follows
    change (cs.map Prod.fst,cs.map Prod.snd)=readPadded u v marker c (triggerStart c first)
      (padResidue c (-1)) S at ce
    rw [←ce] at eqn
    exact eqn
  have gs := groupFeed_completions c (init,false) (groupBitStep step)
    (fun d => (finish d.1,d.2)) (c+1) (init,false) ps
  have gg := groupLabels_eq_group c init step finish cs false
  dsimp only at gs gg ⊢
  rw [←pe]
  change ((groupFeed _ _ _ _ _ _ ps).1.filterMap LevelEvent.done?).map Prod.fst = _ ∧ _
  rw [←gs] at gg
  exact ⟨gg.1,gg.2.1,gg.2.2,groupFeed_leaves _ _ _ _ _ _ ps⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.FusedLevel -/
section
namespace ExactPatternStream.ImplementationProof
variable {I D B : Type}

private theorem lemma92FusedLevel_markers_last (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker : Label) (n : ℕ) (d : D) (bit : Bool) :
    groupFeed c (init,false) (groupBitStep step) (fun p=>(finish p.1,p.2))
      n (d,bit) (markerEvents item marker (n+1)) =
      (List.replicate (n+1) (.leaf item)++[.done (finish (addMarkers step marker (n+1) d),true)],
        c+1,(init,false)) := by
  induction n generalizing d bit with
  | zero => rfl
  | succ n ih =>
    have sub:=ih (step d marker) false
    change (LevelEvent.leaf item::(groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).1,
      (groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).2)=_
    rw [sub]
    rfl

theorem fused_packet_correct (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker a : Label) (hit : Bool) (r : ℕ) (d : D) (bit : Bool) :
    let p:=fusedPacket c init step finish marker a hit r d
    groupFeed c (init,false) (groupBitStep step) (fun q=>(finish q.1,q.2)) r (d,bit)
      (padPacket item marker a hit r)=(p.events item,p.remaining,p.state) := by
  cases hit with
  | false => cases r <;> rfl
  | true =>
    cases r with
    | zero => rfl
    | succ n => exact lemma92FusedLevel_markers_last c item init step finish marker n (step d a) false

theorem pad_reset (c : ℕ) : (padResidue c (-1)).val=c+1 := by
  change ((-1:ℤ)%((c:ℤ)+2)).toNat=c+1
  rw [show (-1:ℤ)=(c:ℤ)+1-((c:ℤ)+2) by ring,Int.sub_emod_right,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem fused_countdown (c : ℕ) (init : D) (step : D→Label→D) (finish : D→B)
    (marker a : Label) (hit : Bool) (r : Fin (c+2)) (d : D) :
    (fusedPacket c init step finish marker a hit r.val d).remaining=(padEmit c marker a hit r).2.val := by
  cases hit with
  | true => exact (pad_reset c).symm
  | false =>
    obtain ⟨n,hn⟩:=r
    cases n with
    | zero => exact (pad_reset c).symm
    | succ n =>
      change n=((((n+1:ℕ):ℤ)-1)%((c:ℤ)+2)).toNat
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega

theorem fused_read_correct (u v marker : Label) (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (q : TriggerState c) (r : Fin (c+2)) (d : D×Bool) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish q r.val d es=
      (groupFeed c (init,false) (groupBitStep step) (fun z=>(finish z.1,z.2))
        r.val d (padForward u v marker c item q r es)).1 := by
  induction es generalizing q r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      exact congrArg (List.cons (LevelEvent.leaf (α:=B×Bool) x)) (ih q r d)
    | done a =>
      have cp:=fused_packet_correct c item init step finish marker a (triggerHit u v c q a) r.val d.1 d.2
      have count:=fused_countdown c init step finish marker a (triggerHit u v c q a) r d.1
      simp only [fusedRead,padForward,groupFeed_append,cp]
      rw [count,ih]

theorem fused_level (u v marker : Label) (c : ℕ) (item : I) (first : Bool)
    (init : D) (step : D→Label→D) (finish : D→B) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish (triggerStart c first) (c+1) (init,false) es =
      (runLevel u v marker c item first init step finish es).1 := by
  simpa [runLevel,pad_reset] using
    fused_read_correct u v marker c item init step finish (triggerStart c first) (padResidue c (-1)) (init,false) es

end ExactPatternStream.ImplementationProof
end

/- Stage.FlatScheduler -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

private theorem lemma92FlatScheduler_bypass {I S R : Type} (sink : R→LevelEvent I Label→R) (fs : List (FlatStage I S))
    (item : I) (n : ℕ) (tail : List (LevelEvent I Label)) (acc : R) :
    sweepHandler.feed sink fs acc (List.replicate n (.leaf item)++tail)=
      sweepHandler.feed sink fs (repeatLeaves sink item n acc) tail := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change sweepHandler.feed sink fs (sink acc (.leaf item)) (List.replicate n (.leaf item)++tail)=_
    exact ih _

private theorem lemma92FlatScheduler_sweep_one {I S R : Type} (sink : R→LevelEvent I Label→R) (f : FlatStage I S)
    (fs : List (FlatStage I S)) (acc : R) (e : LevelEvent I Label) :
    let z:=singleFlat f e
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.push sink (f::fs) acc e=(z.1::q.1,q.2) := by
  cases e with
  | leaf _ => rfl
  | done a =>
    let z:=f.update f.state a
    let up:={f with state:=z.1}
    let base:=repeatLeaves sink f.item z.2.1 acc
    let tail:=z.2.2.toList.map (fun v => LevelEvent.done (L:=I) v)
    change (up::(sweep sink fs z.2.2 base).1,(sweep sink fs z.2.2 base).2)=
      (up::(sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).1,
        (sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).2)
    rw [lemma92FlatScheduler_bypass]
    dsimp only [base,tail]
    cases h : z.2.2 with
    | none => cases fs <;> rfl
    | some v => rfl

private theorem lemma92FlatScheduler_sweep_batch {I S R : Type} (sink : R→LevelEvent I Label→R)
    (f : FlatStage I S) (fs : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    let z:=events singleFlat f es
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.feed sink (f::fs) acc es=(z.1::q.1,q.2) := by
  induction es generalizing f fs acc with
  | nil => rfl
  | cons x xs ih =>
    have step:=lemma92FlatScheduler_sweep_one sink f fs acc x
    dsimp only at step
    simp only [Handler.feed,List.foldl_cons,step,events,List.foldl_append]
    apply ih

theorem sweep_correct {I S R : Type} (sink : R→LevelEvent I Label→R)
    (stages : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    (sweepHandler.feed sink stages acc es).2=(flatSequence stages es).foldl sink acc := by
  induction stages generalizing acc es with
  | nil =>
    induction es generalizing acc with
    | nil => rfl
    | cons e es ih => cases e <;> exact ih _
  | cons f fs ih =>
    rw [lemma92FlatScheduler_sweep_batch]; exact ih _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPacket -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem packet_sweep {I S R : Type} (sink : R→LevelEvent I Label→R)
    (fs : List (FlatStage I S)) (carry : Option Label) (r : R) :
    let q:=packetSweep fs carry
    sweep sink fs carry r=(q.1,q.2.trace.foldl sink r) := by
  have repeated (i : I) (n : ℕ) (x : R) :
      repeatLeaves sink i n x=(List.replicate n (LevelEvent.leaf i)).foldl sink x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [repeatLeaves,List.replicate_succ,List.foldl_cons] using ih (sink x (.leaf i))
  induction fs generalizing carry r with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some a =>
      let z:=f.update f.state a
      let up:=packetSweep fs z.2.2
      change ({f with state:=z.1}::(sweep sink fs z.2.2 _).1,(sweep sink fs z.2.2 _).2)=_
      rw [ih,repeated]
      simp [packetSweep,TopPacket.trace,z,List.foldl_append]

theorem discover_packet {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (packet : TopPacket LeafItem) (future : List (LevelEvent LeafItem Label)) :
    let z:=probePacket a q d packet
    discoverDigest a q d (packet.trace++future)=
      if z.2.2 then ((z.1,z.2.1),some future) else discoverDigest a z.1 z.2.1 future := by
  have leaves (ls : List LeafItem) (tail : List (LevelEvent LeafItem Label)) (init : ℕ×ZMod p) :
      discoverDigest a q init (ls.map LevelEvent.leaf++tail)=
        discoverDigest a q (ls.foldl (fun t i=> patternStep a t (some i)) init) tail := by
    induction ls generalizing init with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,x⟩:=packet
  cases x with
  | none => simpa [TopPacket.trace,probePacket] using leaves ls future d
  | some x =>
    rw [TopPacket.trace,List.append_assoc,leaves]
    simp [probePacket,discoverDigest]
    split <;> simp_all

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingSweep -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

private theorem lemma92TrainingSweep_probe_trace {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (v : TopPacket LeafItem) :
    v.trace.foldl (trainSink a) (q,d,false)=probePacket a q d v := by
  have items (ls : List LeafItem) (t : ℕ×ZMod p) :
      (ls.map (LevelEvent.leaf (α:=Label))).foldl (trainSink a) (q,t,false) =
        (q,ls.foldl (fun b x=> patternStep a b (some x)) t,false) := by
    induction ls generalizing t with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,parent⟩:=v
  cases parent <;> simp [TopPacket.trace,List.foldl_append,items,probePacket,trainSink]

theorem train_sweep_discover {p : ℕ} {S : Type} (a : ZMod p) (fs : List (FlatStage LeafItem S))
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (future : List (LevelEvent LeafItem Label)) :
    let v:=packetSweep fs (some (.raw x))
    let next:=trainSweep a fs q d x
    next.1=v.1 ∧ discoverDigest a q d (.leaf (.one (.sym x))::(v.2.trace++future))=
      if next.2.2.2 then ((next.2.1,next.2.2.1),some future)
      else discoverDigest a next.2.1 next.2.2.1 future := by
  unfold trainSweep
  rw [packet_sweep,lemma92TrainingSweep_probe_trace]
  exact ⟨rfl,discover_packet a q _ _ _⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingBank -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem bank_cut {S : Type} (fs : PatternBank S) (x : ℕ) (tail : TrainingEvents) :
    let packet:=packetSweep fs (some (.raw x))
    flatSequence fs (.leaf (.one (.sym x)) :: .done (.raw x) :: tail)=
      .leaf (.one (.sym x)) :: (packet.2.trace++flatSequence packet.1 tail) := by
  let append:=fun (s : TrainingEvents) (e : LevelEvent LeafItem Label)=> s++[e]
  have collect (es ys : TrainingEvents) : es.foldl append ys=ys++es := by
    induction es generalizing ys with
    | nil => simp
    | cons e es ih => simp [append,ih,List.append_assoc]
  have full:=sweep_correct append fs [] (.leaf (.one (.sym x)) :: .done (.raw x) :: tail)
  change (sweepHandler.feed append (sweep append fs (some (.raw x)) _).1
    (sweep append fs (some (.raw x)) _).2 tail).2=_ at full
  rw [packet_sweep,sweep_correct,collect,collect,collect] at full
  simpa [sweepHandler,append,List.append_assoc] using full.symm

private theorem lemma92TrainingBank_bank_append {S : Type} (fs gs : PatternBank S) (es : TrainingEvents) :
    flatSequence (fs++gs) es=flatSequence gs (flatSequence fs es) := by
  induction fs generalizing es with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem training_cut {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (state : TrainingState S p) (x : ℕ) (tail : TrainingEvents) :
    trainingView install a (trainingTick install a state x) tail=
      trainingView install a state (.leaf (.one (.sym x)) :: .done (.raw x) :: tail) := by
  cases state with
  | finished v => rfl
  | reading fs rows t =>
    obtain ⟨fsEq,dis⟩:=train_sweep_discover a fs t.probe t.digest x
      (flatSequence (packetSweep fs (some (.raw x))).1 tail)
    cases hflag : (trainSweep a fs t.probe t.digest x).2.2.2 with
    | false =>
      simp only [hflag,Bool.false_eq_true,if_false] at dis
      cases hf : t.fuel <;>
        simp only [trainingTick,hflag,Bool.false_eq_true,if_false,trainingView,hf,bank_cut,batchTraining,fsEq,dis]
    | true =>
      simp only [hflag,if_true] at dis
      cases hf : t.fuel <;> cases hq : (trainSweep a fs t.probe t.digest x).2.1 <;>
        simp only [trainingTick,hflag,if_true,hf,hq,trainingView,bank_cut,batchTraining,dis,fsEq,lemma92TrainingBank_bank_append]

private theorem lemma92TrainingBank_flat_empty {S : Type} (fs : PatternBank S) : flatSequence fs []=[] := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ih

theorem training_one_pass {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (state : TrainingState S p) (xs : List ℕ) :
    afterTraining (xs.foldl (trainingTick install a) state)=trainingView install a state (trainingWords xs) := by
  induction xs generalizing state with
  | nil =>
    cases state with
    | finished v => rfl
    | reading fs rows t =>
      change _=batchTraining install a _ _ _ _ _ _ (flatSequence fs [])
      rw [lemma92TrainingBank_flat_empty]
      cases hf : t.fuel <;> simp [batchTraining,discoverDigest,afterTraining]
  | cons x xs ih =>
    exact (ih (trainingTick install a state x)).trans (training_cut install a state x (trainingWords xs))

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportReplay -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

variable {Item δ β : Type*}

private theorem lemma92OnlineReportReplay_forward_append (u v marker : Label) (c : ℕ) (item : Item) (q : TriggerState c)
    (r : Fin (c+2)) (pre rest : List (LevelEvent Item Label)) :
    let s := (pre.filterMap LevelEvent.done?).foldl (padNext u v c) (q,r)
    padForward u v marker c item q r (pre++rest) =
      padForward u v marker c item q r pre ++ padForward u v marker c item s.1 s.2 rest := by
  induction pre generalizing q r with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf a => simpa [padForward] using congrArg (List.cons (.leaf a)) (ih q r)
    | done a =>
      simp only [List.cons_append,padForward,LevelEvent.done_cons_done,List.foldl_cons,List.append_assoc]
      rw [ih]
      cases h : triggerHit u v c q a <;> simp [padNext,padEmit,h]

private theorem lemma92OnlineReportReplay_replay_padded (u v marker : Label) (c : ℕ) (item : Item) (q : TriggerState c)
    (r : Fin (c+2)) (pre : List (LevelEvent Item Label)) :
    (padForward u v marker c item q r pre).filterMap LevelEvent.done? =
    (padForward u v marker c item q r ((pre.filterMap LevelEvent.done?).map LevelEvent.done)).filterMap
      LevelEvent.done? := by
  induction pre generalizing q r with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf a => simpa [padForward] using ih q r
    | done a => simp [padForward,List.filterMap_append,ih]

theorem replay_parents (u v marker : Label) (c : ℕ) (item : Item) (first : Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (pre : List (LevelEvent Item Label)) :
    (runLevel u v marker c item first init step finish pre).1.filterMap LevelEvent.done? =
      (runLevel u v marker c item first init step finish
        ((pre.filterMap LevelEvent.done?).map LevelEvent.done)).1.filterMap LevelEvent.done? := by
  let q:=triggerStart c first; let r:=padResidue c (-1)
  let ps (es : List (LevelEvent Item Label)):=padForward u v marker c item q r es
  have law (es : List (LevelEvent Item Label)):=congrArg Prod.fst (groupFeed_completions c
    (init,false) (groupBitStep step) (fun d=>(finish d.1,d.2)) (c+1) (init,false) (ps es))
  change (runLevel u v marker c item first init step finish pre).1.filterMap LevelEvent.done?=_
  calc
    _=(groupLabels c (init,false) (groupBitStep step) (fun d=>(finish d.1,d.2))
      (c+1) (init,false) ((ps pre).filterMap LevelEvent.done?)).1 := law pre
    _=_ := by rw [show (ps pre).filterMap LevelEvent.done?=_ from lemma92OnlineReportReplay_replay_padded u v marker c item q r pre]
              exact (law _).symm

theorem resume_exact (u v marker : Label) (c : ℕ) (item : Item) (first : Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (pre rest : List (LevelEvent Item Label)) :
    let before:=runLevel u v marker c item first init step finish pre
    let after:=resumeAfter u v marker c item first init step finish (pre.filterMap LevelEvent.done?) rest
    runLevel u v marker c item first init step finish (pre++rest)=(before.1++after.1,after.2) := by
  let q:=triggerStart c first; let r:=padResidue c (-1)
  let pp:=padForward u v marker c item q r pre
  let gg:=(groupFeed c (init,false) (groupBitStep step) (fun d=>(finish d.1,d.2))
    (c+1) (init,false) pp)
  have st:=congrArg Prod.snd (groupFeed_completions c (init,false) (groupBitStep step)
    (fun d=>(finish d.1,d.2)) (c+1) (init,false) pp)
  change gg.2=(groupLabels _ _ _ _ _ _ (pp.filterMap LevelEvent.done?)).2 at st
  have eqn:=lemma92OnlineReportReplay_replay_padded u v marker c item q r pre
  change pp.filterMap LevelEvent.done?=_ at eqn
  rw [eqn] at st
  unfold runLevel resumeAfter
  rw [lemma92OnlineReportReplay_forward_append,groupFeed_append]
  dsimp only
  change (gg.1++(groupFeed _ _ _ _ gg.2.1 gg.2.2 _).1,
    (groupFeed _ _ _ _ gg.2.1 gg.2.2 _).2)=_
  rw [st]

theorem resume_first_group (u v marker head : Label) (c : ℕ) (item : Item) (first : Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (pre rest : List (LevelEvent Item Label))
    (seen : pre.filterMap LevelEvent.done?=([head]++List.replicate c u)++[v]) :
    let before:=runLevel u v marker c item first init step finish pre
    let after:=resumeAfter u v marker c item first init step finish (([head]++List.replicate c u)++[v]) rest
    runLevel u v marker c item first init step finish (pre++rest)=(before.1++after.1,after.2) := by
  simpa only [seen] using resume_exact u v marker c item first init step finish pre rest

end ExactPatternStream.OnlineReport
end

/- Stage.ExpandWindows -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem pad_as_expand {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) :
    (pad S C u c v z).1=expand S (padRho S C u c v) z := by
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let H:=expand S r z
  have lh : H.length=r S.length := by simp [H,expand]
  change W=H
  apply List.ext_getElem ((pad_sizes S C u v z c hne).1.trans lh.symm)
  intro j hj hk
  change j< W.length at hj
  suffices W.getD j z=H.getD j z by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using this
  by_cases hit : ∃ k< S.length,r k=j
  · obtain ⟨k,hi,rfl⟩:=hit
    exact (copied_symbol S C u v z c k hne hi).trans (expand_eq S r z (rho_strict ..) hi).symm
  have he:=expand_other S r z j (fun k hk e => hit ⟨k,hk,e⟩)
  apply Eq.trans _ he.symm
  by_contra! h
  exact hit (pad_support S C u v z c hne hz j h)

theorem erase_before {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (q : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (hq : q≤ S.length) :
    erase ((expand S r z).take (r q)) z=S.take q := by
  induction q with
  | zero => simp [h0,erase]
  | succ q ih =>
    have hlt : q< S.length := hq
    have he:=position_split S r hr z q hlt
    rw [prefix_split _ (r q) (r (q+1)) (hr.monotone (by omega)),he,List.take_succ_eq_append_getElem hlt]
    have hh:=ih hlt.le
    have hne : S[q]≠z := by intro e; exact hz (e ▸ List.getElem_mem hlt)
    simpa [erase,List.filter_append,List.filter_cons,List.filter_replicate,hne] using congrArg (· ++ [S[q]]) hh

end ExactPatternStream.SoundProof
end

/- Stage.OnlineTraceExpand -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.SoundProof

variable {L α β : Type*}

private theorem lemma92OnlineTraceExpand_markers_unmark (item : L) (marker : Label) (n : ℕ) :
    (markerNodes item marker n).map unmark=List.replicate n ([item],marker) := by
  induction n <;> simp [markerNodes,unmark,List.replicate_succ, *]

private theorem lemma92OnlineTraceExpand_packet_unmark (item : L) (marker : Label) (n : TraceNode L Label) (hit : Bool) (k : ℕ) :
    (packetNodes item marker n hit k).map unmark =
      n :: List.replicate (if hit then k else 0) ([item],marker) := by
  cases hit <;> simp [packetNodes,unmark,lemma92OnlineTraceExpand_markers_unmark]

private theorem lemma92OnlineTraceExpand_stream_erasure (u v marker : Label) (c : ℕ) (item : L)
    (q : TriggerState c) (r : Fin (c+2)) (xs : List (TraceNode L Label))
    (fresh : marker∉xs.map Prod.snd) :
    let p := (paddedTraceNodes u v marker c item q r xs).map unmark
    p.filter (fun z=> z.2!=marker)=xs ∧ ∀ z∈p, z.2=marker → z=([item],marker) := by
  induction xs generalizing q r with
  | nil => simp [paddedTraceNodes]
  | cons x xs ih =>
    have ha : x.2≠marker := by intro h; exact fresh (by simp [h])
    have hx : marker∉xs.map Prod.snd := by simpa [Ne.symm ha] using fresh
    obtain ⟨he,hm⟩ := ih (triggerRead u c q x.2)
      (padEmit c marker x.2 (triggerHit u v c q x.2) r).2 hx
    simp only [paddedTraceNodes,List.map_append,lemma92OnlineTraceExpand_packet_unmark,List.cons_append]
    constructor
    · simp [List.filter_append,List.filter_replicate,ha,he]
    · intro z hz eqn
      rcases List.mem_cons.mp hz with h|h
      · exact False.elim (ha (h ▸ eqn))
      · rcases List.mem_append.mp h with h|h
        · exact (List.mem_replicate.mp h).2
        · exact hm z h eqn

private theorem lemma92OnlineTraceExpand_mask_unique (p : α → Bool) (z : α) (xs ys : List α)
    (mask : xs.map p=ys.map p) (non : xs.filter (fun x=> !p x)=ys.filter (fun x=> !p x))
    (xm : ∀ x∈xs,p x=true → x=z) (ym : ∀ y∈ys,p y=true → y=z) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using mask.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at mask
    | cons y ys =>
      obtain ⟨bits,rest⟩:=List.cons.inj mask
      have xx := xm x (.head _)
      have yy := ym y (.head _)
      cases h : p x with
      | true =>
        have k : p y=true := bits ▸ h
        simp [h,k] at non
        exact congrArg₂ List.cons ((xx h).trans (yy k).symm)
          (ih ys rest non (fun a ha=> xm a (.tail _ ha)) (fun a ha=> ym a (.tail _ ha)))
      | false =>
        have k : p y=false := bits ▸ h
        simp [h,k] at non
        exact congrArg₂ List.cons non.1 (ih ys rest non.2
          (fun a ha=> xm a (.tail _ ha)) (fun a ha=> ym a (.tail _ ha)))

theorem map_expand (f : α → β) (S : List α) (ρ : ℕ → ℕ) (z : α) :
    (expand S ρ z).map f=expand (S.map f) ρ (f z) := by
  simp only [expand,List.map_map,List.length_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  cases h : (List.range S.length).find? (fun j => ρ j == i) with
  | none => rfl
  | some j => simp [List.getD_eq_getElem?_getD]

private theorem lemma92OnlineTraceExpand_mem_expand (S : List α) (ρ : ℕ → ℕ) (z x : α) (h : x∈expand S ρ z) :
    x=z ∨ x∈S := by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
  cases e : (List.range S.length).find? (fun j=> ρ j==i) with
  | none => simp [e]
  | some j =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some e)
    simp [e,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hmem]

theorem paddedTraceNodes_expand (u v marker : Label) (c : ℕ) (item : L)
    (nodes : List (TraceNode L Label)) (A : List Bool) (hne : u≠v) (fresh : marker∉nodes.map Prod.snd)
    (follows : ∀ j, 1≤ j → j≤ nodes.length →
      A.getD j false=alphaOf ((nodes.map Prod.snd).getD (j-1) default)) :
    let S:=nodes.map Prod.snd
    let q:=triggerStart c (A.getD 0 false)
    let r:=padResidue c (-1)
    (paddedTraceNodes u v marker c item q r nodes).map unmark =
      expand nodes (padRho S A u c v) ([item],marker) := by
  classical
  let S := nodes.map Prod.snd
  let z : TraceNode L Label := ([item],marker)
  let ρ := padRho S A u c v
  let q := triggerStart c (A.getD 0 false)
  let r := padResidue c (-1)
  let ns := paddedTraceNodes u v marker c item q r nodes
  let xs := ns.map unmark
  let ys := expand nodes ρ z
  have shape : xs.map Prod.snd = (pad S A u c v marker).1 := by
    have hc := padForward_completions u v marker c item q r (levelTrace nodes [])
    rw [padTrace_exact,trace_completions,trace_completions] at hc
    have hp := readPadded_of_following S A u v marker c hne (by simpa [S] using follows)
    have hw := congrArg Prod.fst hp
    rw [←hc] at hw
    simpa [xs,ns,unmark,List.map_map,Function.comp_def] using hw
  have shape' : ys.map Prod.snd = (pad S A u c v marker).1 := by
    exact (map_expand Prod.snd nodes ρ z).trans (pad_as_expand S A u v marker c hne fresh).symm
  have er := lemma92OnlineTraceExpand_stream_erasure u v marker c item q r nodes fresh
  have em : ∀ x∈ys,x.2=marker → x=z := by
    intro x hx eqn
    rcases lemma92OnlineTraceExpand_mem_expand nodes ρ z x hx with h|h
    · exact h
    · exact False.elim (fresh (List.mem_map.mpr ⟨x,h,eqn⟩))
  have nz : z∉nodes := by intro hz; exact fresh (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have h0 : ρ 0=0 := by
    dsimp [ρ,padRho]; cases trigOcc S A u c v <;> simp [padShift]
  have eraseY := erase_before nodes ρ z nodes.length (rho_strict ..) h0 nz le_rfl
  have rawY : erase ys z=nodes := by
    have len : (expand nodes ρ z).length≤ ρ nodes.length := by simp [expand]
    simpa only [List.take_of_length_le len,List.take_length] using eraseY
  have filt : ys.filter (fun x=> x.2!=marker)=nodes := by
    rw [←rawY]; unfold erase
    apply List.filter_congr
    intro a h
    have iff : a.2=marker ↔ a=z := ⟨em a h,fun he=> he ▸ rfl⟩
    by_cases e : a.2=marker
    · simp [iff.mp e,z]
    · simp [e, (iff.not.mp e)]
  apply lemma92OnlineTraceExpand_mask_unique (fun x : TraceNode L Label=> decide (x.2=marker)) z xs ys
  · have h:=congrArg (List.map (fun lab=> decide (lab=marker))) (shape.trans shape'.symm)
    simpa [List.map_map,Function.comp_def] using h
  · have b (a : TraceNode L Label) : (!decide (a.2=marker))=(a.2!=marker) := by
      by_cases e : a.2=marker <;> simp [e]
    simpa only [b] using er.1.trans filt.symm
  · intro a h ht; exact er.2 a h (of_decide_eq_true ht)
  · intro a h ht; exact em a h (of_decide_eq_true ht)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineLevelTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {L δ β : Type*}

theorem runLevel_trace (u v marker : Label) (c : ℕ) (item : L) (A : List Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (nodes : List (TraceNode L Label)) (trailing : List L)
    (hne : u≠v) (fresh : marker∉nodes.map Prod.snd)
    (follows : ∀ j, 1≤ j → j≤ nodes.length →
      A.getD j false=alphaOf ((nodes.map Prod.snd).getD (j-1) default)) :
    let S:=nodes.map Prod.snd
    let X:=expand nodes (padRho S A u c v) ([item],marker)
    let g:=c+2
    let R:=slice X ((X.length/g)*g) X.length
    let out:=(runLevel u v marker c item (A.getD 0 false) init step finish (levelTrace nodes trailing)).1
    out=levelTrace ((chunks (fun block=> block.flatMap Prod.fst) X g).zip
      (out.filterMap LevelEvent.done?)) (R.flatMap Prod.fst++trailing) := by
  let S:=nodes.map Prod.snd
  let X:=expand nodes (padRho S A u c v) ([item],marker)
  let g:=c+2
  let ns:=paddedTraceNodes u v marker c item (triggerStart c (A.getD 0 false)) (padResidue c (-1)) nodes
  let fin:=fun d : δ×Bool=>(finish d.1,d.2)
  let ps:=chunks (groupedNode (init,false) (groupBitStep step) fin) ns g
  let rem:=slice ns ((ns.length/g)*g) ns.length
  have raw : ns.map unmark=X := paddedTraceNodes_expand u v marker c item nodes A hne fresh follows
  have lens : X.length=ns.length := by rw [←raw,List.length_map]
  have slice_raw (i j : ℕ) : slice X i j=(slice ns i j).map unmark := by rw [←raw]; simp [slice]
  have leaves (xs : List (TraceNode L (Label×Bool))) :
      (xs.map unmark).flatMap Prod.fst=xs.flatMap Prod.fst := by
    simp [unmark,List.flatMap_map,Function.comp_def]
  have shape : ps.map Prod.fst=chunks (fun X=> X.flatMap Prod.fst) X g := by
    simp [ps,chunks,groupedNode,List.map_map,Function.comp_def,lens,slice_raw,leaves]
  have tail : (slice X ((X.length/g)*g) X.length).flatMap Prod.fst = rem.flatMap Prod.fst := by
    rw [lens,slice_raw,leaves]
  have h:=groupTrace_exact c (init,false) (groupBitStep step) fin ns trailing
  have stream : (runLevel u v marker c item (A.getD 0 false) init step finish (levelTrace nodes trailing)).1 =
      levelTrace ps (rem.flatMap Prod.fst++trailing) := by
    unfold runLevel
    rw [padTrace_exact]
    exact h
  dsimp only
  change _=levelTrace ((chunks _ X g).zip _) ((slice X _ _).flatMap Prod.fst++_)
  rw [stream,trace_completions,tail]
  exact congrArg (fun ns => levelTrace ns (rem.flatMap Prod.fst++trailing)) (List.zip_of_prod shape rfl)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineBuildLevel -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.SoundProof

theorem labels_padGroup (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (hne : u≠v) (fresh : Label.marker i∉labels S) :
    let p := pad (labels S) A u c v (.marker i)
    let G := padGroup F i w u c v S A
    group p.1 p.2 c (parentLabel F i u v c) =
      (labels G.2.2.2.2.1,G.2.2.2.2.2.1,labels G.2.2.2.2.2.2) := by
  let Z := payload S A i w u c v
  let W := (pad (labels S) A u c v (.marker i)).1
  let B := (pad (labels S) A u c v (.marker i)).2
  let g := c+2
  have zw : Z.map (fun p => p.2.label)=W := by
    have hp := (payload_spec S A i w u c v hne).2.2
    have pl := padded_labels S A u v c i w hne fresh
    calc
      _ = labels (Z.map Prod.snd) := by simp [labels,List.map_map,Function.comp_def]
      _ = W := by rw [show Z.map Prod.snd = paddedNodes S A i w u c v from hp]; exact pl
  have len : W.length=Z.length := by rw [←zw,List.length_map]
  have sl (x y : ℕ) : slice W x y=(slice Z x y).map (fun p=> p.2.label) := by
    rw [←zw]; simp [slice]
  change ((List.range (W.length/g)).map (fun j=> parentLabel F i u v c (slice W (j*g) ((j+1)*g))),
    (List.range (W.length/g+1)).map (fun j=> B.getD (j*g) false),
    slice W ((W.length/g)*g) W.length) = _
  change _ = (labels ((List.range (Z.length/g)).map
    (fun j=> parentNode F i u v c (slice Z (j*g) ((j+1)*g)))),
    (List.range (Z.length/g+1)).map (fun j=> B.getD (j*g) false),
    labels ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd))
  rw [len]
  simp only [labels,List.map_map,Function.comp_def,sl,parentNode,parentLabel,ParseTree.label]

private theorem lemma92OnlineBuildLevel_group_congr_full {α β : Type*} (S : List α) (A : List Bool) (c : ℕ)
    (f k : List α → β) (eqn : ∀ X∈chunks id S (c+2), f X=k X) :
    group S A c f=group S A c k := by
  apply Prod.ext
  · change (List.range _).map _=(List.range _).map _
    apply List.map_congr_left
    intro j hj
    exact eqn _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  · rfl

theorem runLevel_eq_padGroup {L δ : Type*} (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (item : L) (init : δ) (step : δ → Label → δ)
    (finish : δ → Label) (es : List (LevelEvent L Label))
    (hne : u≠v) (fresh : Label.marker i∉labels S) (completions : es.filterMap LevelEvent.done?=labels S)
    (follows : ∀ j, 1≤ j → j≤(labels S).length →
      A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (correct : ∀ X ∈ chunks id (pad (labels S) A u c v (.marker i)).1 (c+2),
      finish (X.foldl step init)=parentLabel F i u v c X) :
    let G := padGroup F i w u c v S A
    let e := runLevel u v (.marker i) c item (A.getD 0 false) init step finish es
    let done := e.1.filterMap LevelEvent.done?
    done.map Prod.fst=labels G.2.2.2.2.1 ∧ false::done.map Prod.snd=G.2.2.2.2.2.1 ∧
      e.2.2.1=(labels G.2.2.2.2.2.2).foldl step init := by
  have h := runLevel_exact u v (.marker i) c item init step finish es A hne
    (by simpa only [completions] using follows)
  dsimp only at h ⊢
  rw [completions,lemma92OnlineBuildLevel_group_congr_full _ _ _ _ _ correct,labels_padGroup F S A u v c i w hne fresh] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineTreeTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {L α β δ : Type*}

theorem map_levelTrace (f : α→β) (ns : List (TraceNode L α)) (xs : List L) :
    (levelTrace ns xs).map (LevelEvent.mapDone f)=
      levelTrace (ns.map (fun n=>(n.1,f n.2))) xs := by
  have leaves (ys : List L) :
      (ys.map LevelEvent.leaf).map (LevelEvent.mapDone f)=ys.map LevelEvent.leaf := by
    simp [List.map_map,Function.comp_def,LevelEvent.mapDone]
  induction ns with
  | nil => simp [levelTrace,leaves]
  | cons n ns ih =>
    have eqv (a : TraceNode L α) (rs : List (TraceNode L α)) :
        levelTrace (a::rs) xs=nodeEvents a++levelTrace rs xs := by
      simp [levelTrace,List.append_assoc]
    have eqv' (a : TraceNode L β) (rs : List (TraceNode L β)) :
        levelTrace (a::rs) xs=nodeEvents a++levelTrace rs xs := by
      simp [levelTrace,List.append_assoc]
    rw [eqv,List.map_cons,eqv',List.map_append,ih]
    simp [nodeEvents,leaves,LevelEvent.mapDone]

private theorem lemma92OnlineTreeTrace_zip_map_right (f : α→β) (xs : List L) (ys : List α) :
    (xs.zip ys).map (fun n=>(n.1,f n.2))=xs.zip (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [ih]

theorem runLevel_treeTrace (F : GroupHash) (items : ParseTree→List L)
    (S stack : List ParseTree) (A : List Bool) (u v : Label) (c i w : ℕ) (item : L)
    (init : δ) (step : δ → Label → δ) (finish : δ → Label)
    (hne : u≠v) (fresh : Label.marker i∉labels S)
    (follows : ∀ j, 1≤ j → j≤(labels S).length →
      A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (correct : ∀ X ∈ chunks id (pad (labels S) A u c v (.marker i)).1 (c+2),
      finish (X.foldl step init)=parentLabel F i u v c X)
    (padItem : items (.padding i w)=[item])
    (parentItems : ∀ cs,items (parentNode F i u v c cs)=cs.flatMap (fun p=> items p.2)) :
    let G:=padGroup F i w u c v S A
    let input:=levelTrace (S.map (frameOf items)) (stack.flatMap items)
    let out:=(runLevel u v (.marker i) c item (A.getD 0 false) init step finish input).1
    out.map (LevelEvent.mapDone Prod.fst) =
      levelTrace (G.2.2.2.2.1.map (frameOf items)) ((G.2.2.2.2.2.2++stack).flatMap items) := by
  let ns:=S.map (frameOf items)
  let trailing:=stack.flatMap items
  let Z:=payload S A i w u c v
  let G:=padGroup F i w u c v S A
  let ρ:=padRho (labels S) A u c v
  let X:=expand ns ρ ([item],Label.marker i)
  let g:=c+2
  let R:=slice X ((X.length/g)*g) X.length
  let out:=(runLevel u v (.marker i) c item (A.getD 0 false) init step finish (levelTrace ns trailing)).1
  have labs : ns.map Prod.snd=labels S := by simp [ns,frameOf,labels,List.map_map,Function.comp_def]
  have hz : Z.map Prod.snd=paddedNodes S A i w u c v := (payload_spec S A i w u c v hne).2.2
  have eX : X=Z.map (fun p=> frameOf items p.2) := by
    have e:=map_expand (frameOf items) S ρ (.padding i w)
    have ep : frameOf items (.padding i w)=([item],Label.marker i) := by simp [frameOf,padItem,ParseTree.label]
    rw [ep] at e
    calc
      X = (paddedNodes S A i w u c v).map (frameOf items) := e.symm
      _ = _ := by rw [←hz]; simp [List.map_map,Function.comp_def]
  have eLen : X.length=Z.length := by rw [eX,List.length_map]
  have eSlice (a b : ℕ) : slice X a b=(slice Z a b).map (fun p=> frameOf items p.2) := by
    rw [eX]; simp [slice]
  have ps : chunks (fun block=> block.flatMap Prod.fst) X g=G.2.2.2.2.1.map items := by
    change _=(chunks (parentNode F i u v c) Z g).map items
    simp [chunks,eLen,eSlice,frameOf,parentItems,List.map_map,List.flatMap_map,Function.comp_def]
  have rem : R.flatMap Prod.fst=G.2.2.2.2.2.2.flatMap items := by
    change (slice X _ X.length).flatMap Prod.fst = ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd).flatMap items
    rw [eLen,eSlice]; simp [frameOf,List.flatMap_map,Function.comp_def]
  have ordered := runLevel_trace u v (.marker i) c item A init step finish ns trailing hne
    (labs ▸ fresh) (by simpa [labs,ns,frameOf,labels,List.map_map,Function.comp_def] using follows)
  dsimp only at ordered
  rw [labs] at ordered
  change out=levelTrace ((chunks _ X g).zip (out.filterMap LevelEvent.done?)) (R.flatMap Prod.fst++trailing) at ordered
  have ds := runLevel_eq_padGroup F S A u v c i w item init step finish (levelTrace ns trailing)
    hne fresh (by rw [trace_completions,labs]) follows correct
  have ed : (out.filterMap LevelEvent.done?).map Prod.fst=labels G.2.2.2.2.1 := ds.1
  have zz : G.2.2.2.2.1.map (frameOf items) = (G.2.2.2.2.1.map items).zip (labels G.2.2.2.2.1) :=
    List.zip_of_prod (by simp [frameOf,List.map_map,Function.comp_def])
      (by simp [frameOf,labels,List.map_map,Function.comp_def])
  change out.map _=levelTrace _ _
  calc
    _ = (levelTrace ((chunks _ X g).zip (out.filterMap LevelEvent.done?))
      (R.flatMap Prod.fst++trailing)).map (LevelEvent.mapDone Prod.fst) := congrArg _ ordered
    _ = _ := by rw [map_levelTrace,lemma92OnlineTreeTrace_zip_map_right,ed,ps,rem,←zz]; simp [trailing,G]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportFirstTrace -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof SoundProof

variable {Item δ β : Type*}

private theorem lemma92OnlineReportFirstTrace_first_pattern_bits (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sp st : List ParseTree)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sp st
    ∀ j< topIndex B, (lvl B j).AP.getD 0 false=false ∧ (lvl B j).AP.getD 1 false=true := by
  dsimp only
  induction fuel generalizing i w P A T C RP RT sp st with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨_,_,_,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj
      cases j with
      | zero => exact ⟨h0,h1⟩
      | succ j =>
        apply ih _ _ _ _ _ _ _ _ _ _ hz ho
        simp [topIndex] at hj ⊢
        omega

theorem reachable_pattern_bits (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    let L:=lvl (build F P T) j
    L.AP.getD 0 false=false ∧ L.AP.getD 1 false=true :=
  lemma92OnlineReportFirstTrace_first_pattern_bits F _ _ _ _ _ _ _ _ _ _ _ rfl (by simp [List.getD]) j hj

private theorem lemma92OnlineReportFirstTrace_first_group_rho (g u v : Label) (c : ℕ) (A : List Bool)
    (z : A.getD 0 false=false) (h : A.getD 1 false=true) :
    let S:=([g]++List.replicate c u)++[v]
    padRho S A u c v (c+2)=c+2 := by
  apply first_trigger_image _ _ _ _ _ _ z
  simp [trigOcc,slice,List.append_assoc,show 1+c+1=c+2 by omega]
  exact ⟨by omega,h⟩

theorem first_group_packet (g u v marker : Label) (c : ℕ) (item : Item) (A : List Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β) (nodes : List (TraceNode Item Label))
    (hne : u≠v) (fresh : marker∉nodes.map Prod.snd)
    (word : nodes.map Prod.snd=([g]++List.replicate c u)++[v])
    (z : A.getD 0 false=false) (h : A.getD 1 false=true)
    (follows : ∀ j, 1≤ j → j≤ nodes.length →
      A.getD j false=alphaOf ((nodes.map Prod.snd).getD (j-1) default)) :
    ∃ (xs : List Item) (a : β×Bool),
      (runLevel u v marker c item false init step finish (levelTrace nodes [])).1=xs.map LevelEvent.leaf++[.done a] := by
  let ns:=paddedTraceNodes u v marker c item (triggerStart c (A.getD 0 false)) (padResidue c (-1)) nodes
  let fin:=fun d : δ×Bool=>(finish d.1,d.2)
  let gn : List (TraceNode Item (Label×Bool))→TraceNode Item (β×Bool):=groupedNode (init,false) (groupBitStep step) fin
  have eqn:=paddedTraceNodes_expand u v marker c item nodes A hne fresh follows
  have len : nodes.length=c+2 := by simpa using congrArg List.length word
  have pLen : ns.length=c+2 := by
    have pl:=congrArg List.length eqn
    change (ns.map unmark).length=_ at pl
    have rho : padRho (nodes.map Prod.snd) A u c v nodes.length=c+2 := by
      rw [word,len]
      exact lemma92OnlineReportFirstTrace_first_group_rho g u v c A z h
    simpa [expand,rho] using pl
  have out:=groupTrace_exact c (init,false) (groupBitStep step) fin ns []
  change (groupFeed _ _ _ _ _ _ _).1=levelTrace (chunks gn ns (c+2)) _ at out
  have pos : 0< c+2 := by omega
  have chunks1 : chunks gn ns (c+2)=[gn ns] := by
    simp [chunks,pLen,Nat.div_self pos,slice,List.take_of_length_le pLen.le]
  rw [chunks1] at out
  refine ⟨(gn ns).1,(gn ns).2,?_⟩
  rw [←z]
  unfold runLevel
  rw [padTrace_exact]
  change (groupFeed _ _ _ _ _ _ (levelTrace ns [])).1=_
  simpa [levelTrace,nodeEvents,pLen,Nat.div_self pos,slice] using out

private theorem lemma92OnlineReportFirstTrace_split_at_completion {γ : Type*} (xs ys : List Item) (a b : γ)
    (as bs : List (LevelEvent Item γ))
    (eqn : xs.map LevelEvent.leaf++ .done a::as=ys.map LevelEvent.leaf++ .done b::bs) : a=b ∧ as=bs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at eqn
    | cons y ys => exact ih ys (List.cons.inj eqn).2

theorem resume_after_parent (u v marker head : Label) (c : ℕ) (item : Item)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (pre rest : List (LevelEvent Item Label)) (seen : pre.filterMap LevelEvent.done?=([head]++List.replicate c u)++[v])
    (xs : List Item) (a : β×Bool) (packet : (runLevel u v marker c item false init step finish pre).1=
      xs.map LevelEvent.leaf++[.done a]) (parent : TraceNode Item β) (tail : List (LevelEvent Item β))
    (stream : ((runLevel u v marker c item false init step finish (pre++rest)).1.map
      (LevelEvent.mapDone Prod.fst))=nodeEvents parent++tail) :
    a.1=parent.2 ∧ (resumeAfter u v marker c item false init step finish (([head]++List.replicate c u)++[v]) rest).1.map
      (LevelEvent.mapDone Prod.fst)=tail := by
  have eqn:=congrArg Prod.fst (resume_first_group u v marker head c item false init step finish pre rest seen)
  dsimp only at eqn
  rw [eqn,packet] at stream
  simp only [List.map_append,List.map_singleton,LevelEvent.mapDone,nodeEvents,List.append_assoc,
    List.singleton_append,List.map_map] at stream
  exact lemma92OnlineReportFirstTrace_split_at_completion xs parent.1 a.1 parent.2 _ _ stream

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineItemTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.OnlineReport

private theorem lemma92OnlineItemTrace_childItems_flat (cs : List (Bool×ParseTree)) :
    childItems cs=cs.flatMap (fun p=> nodeItems p.2) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => cases x; simp [childItems,ih]

theorem runLevel_itemTrace {δ : Type*} (F : GroupHash) (S stack : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (init : δ) (step : δ → Label → δ) (finish : δ → Label)
    (hne : u≠v) (fresh : Label.marker i∉labels S)
    (follows : ∀ j, 1≤ j → j≤(labels S).length →
      A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (correct : ∀ X ∈ chunks id (pad (labels S) A u c v (.marker i)).1 (c+2),
      finish (X.foldl step init)=parentLabel F i u v c X) :
    let G:=padGroup F i w u c v S A
    let input:=levelTrace (S.map (fun t=>(nodeItems t,t.label))) (stack.flatMap nodeItems)
    let out:=(runLevel u v (.marker i) c (.padding w) (A.getD 0 false) init step finish input).1
    out.map (LevelEvent.mapDone Prod.fst) =
      levelTrace (G.2.2.2.2.1.map (fun t=>(nodeItems t,t.label))) ((G.2.2.2.2.2.2++stack).flatMap nodeItems) := by
  apply runLevel_treeTrace F nodeItems S stack A u v c i w (.padding w) init step finish hne fresh follows correct
  · rfl
  · intro cs
    exact lemma92OnlineItemTrace_childItems_flat cs

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof

private theorem lemma92OnlinePatternPromotion_tail_probe (L : Level) (t : ParseTree) (ts : List ParseTree) (e : L.P=t::ts) :
    discoverEvents .first (levelTrace (L.P.map lemma92OnlinePatternPromotion_pf) (L.stackP.flatMap nodeItems))=
      discoverEvents (.symbol (patternHead L)) (patternTail L) := by
  have join : levelTrace (L.P.map lemma92OnlinePatternPromotion_pf) (L.stackP.flatMap nodeItems) =
      (nodeItems t).map LevelEvent.leaf ++ .done t.label :: patternTail L := by
    simp [levelTrace,patternTail,e,nodeEvents,lemma92OnlinePatternPromotion_pf,List.append_assoc] <;> rfl
  rw [join,skip_items]
  simp [discoverEvents,probeRead,Probe.locked,patternHead,labels,e,List.getD_eq_getElem?_getD]

theorem learn_probe {σ p : ℕ} (a : ZMod p) (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) :
    let B:=seededBuild P T ω; let L:=lvl B j
    discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L) =
      ((.fixed (patternHead L) L.u L.c L.v,(0,0)),some (unreadAfter L)) := by
  let B:=seededBuild P T ω; let L:=lvl B j
  have adj : Adjacent (seededF ω) L (lvl B (j+1)):=adjacent (seededF ω) (rawStr P) (rawStr T) j hj
  have span : L.c+2≤ L.P.length:=adj.span
  obtain ⟨t,ts,e⟩:=List.exists_cons_of_length_pos (show 0< L.P.length by omega)
  have full:=discover_reachable (seededF ω) (rawStr P) (rawStr T) j hj
  change discoverEvents .first (levelTrace (L.P.map lemma92OnlinePatternPromotion_pf) (L.stackP.flatMap nodeItems)) =
    (.fixed (patternHead L) L.u L.c L.v,some (unreadAfter L)) at full
  rw [lemma92OnlinePatternPromotion_tail_probe L t ts e] at full
  have probe:=(discoverDigest_probe a (.symbol (patternHead L)) (0,0) (patternTail L)).trans full
  have rest:=congrArg Prod.snd probe
  have dig:=discoverDigest_cleared a (.symbol (patternHead L)) (0,0) (patternTail L) (unreadAfter L) rest
  generalize hz : discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)=out at probe rest dig ⊢
  rcases out with ⟨⟨q,d⟩,r⟩
  simp only at probe rest dig ⊢
  cases probe
  cases dig
  simpa [B,L] using hz

set_option maxHeartbeats 4000000 in

theorem learn_promote {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) :
    let B:=seededBuild P T ω; let L:=lvl B j; let D:=lvl B (j+1)
    promotePattern ω T.length L.i L.w L.c (patternHead L) L.u L.v (unreadAfter L) =
      (patternHead D,patternTail D) := by
  let B:=seededBuild P T ω; let L:=lvl B j; let D:=lvl B (j+1)
  let e:=canonicalParent σ P.length L.i L.c T.length L.u L.v
  let init:=e.init (levelSeed ω L.i (L.g*levelBits σ P.length L.i))
  let finish (q : Fin e.bits→Bool):=let z:=e.out q; Label.node z.1 z.2.1 z.2.2
  let frames:=L.P.map lemma92OnlinePatternPromotion_pf; let ns:=frames.take L.g
  let pre:=levelTrace ns []; let rest:=unreadAfter L
  let seen:=([patternHead L]++List.replicate L.c L.u)++[L.v]
  let reader:=runLevel L.u L.v (.marker L.i) L.c (.padding L.w : LeafItem) false init e.step finish
  have adj : Adjacent (seededF ω) L D:=adjacent (seededF ω) (rawStr P) (rawStr T) j hj
  have sh:=(reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj.le).1
  have fresh : Label.marker L.i∉labels L.P:=sh.noMarkers _
  have follows : AnnotationProof.Follows (labels L.P) L.AP:=(AnnotationProof.level_follows P T ω j hj.le).1
  have bits:=reachable_pattern_bits (seededF ω) (rawStr P) (rawStr T) j hj
  change L.AP.getD 0 false=false ∧ L.AP.getD 1 false=true at bits
  have mapEq : frames.map Prod.snd=labels L.P := by simp [frames,lemma92OnlinePatternPromotion_pf,labels,List.map_map,Function.comp_def]
  have nsLabs : ns.map Prod.snd=(labels L.P).take L.g := by rw [show ns=frames.take L.g from rfl,List.map_take,mapEq]
  have word : ns.map Prod.snd=seen:=nsLabs.trans (discovered_at_level (seededF ω) (rawStr P) (rawStr T) j hj).2.1
  have input := runLevel_itemTrace (seededF ω) L.P L.stackP L.AP L.u L.v L.c L.i L.w init e.step finish
    adj.distinct fresh follows (by
      intro X hX
      have good:=canonical_chunks P T ω hm hmn hn j hj L.P L.AP (.inl ⟨rfl,rfl⟩) X hX
      exact congrArg (fun z : List Bool × (ℕ×ℕ) × Bool=> Label.node z.1 z.2.1 z.2.2) good)
  have joined : pre++rest=levelTrace frames (L.stackP.flatMap nodeItems) := by
    simp only [pre,rest,unreadAfter,ns,frames,levelTrace,List.map_nil,List.append_nil,
      ←List.append_assoc,←List.flatMap_append,List.take_append_drop]
  have complete : (reader (pre++rest)).1.map (LevelEvent.mapDone Prod.fst)=
      levelTrace (D.P.map lemma92OnlinePatternPromotion_pf) (D.stackP.flatMap nodeItems) := by
    rw [joined,adj.next.pat,adj.next.pstack]
    change ((runLevel _ _ _ _ _ false _ _ _ _).1.map (LevelEvent.mapDone Prod.fst))=_
    rw [←bits.1]
    exact input
  have ann (x : ℕ) (hx : 1≤ x) (hw : x≤ ns.length) :
      L.AP.getD x false=alphaOf ((ns.map Prod.snd).getD (x-1) default) := by
    have bounds : x≤ L.g ∧ x≤(labels L.P).length := by
      simpa [ns,frames,labels] using hw
    have eqn : (ns.map Prod.snd).getD (x-1) default=(labels L.P).getD (x-1) default := by
      simp only [nsLabs,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega : x-1< L.g)]
    rw [eqn]
    exact follows x hx bounds.2
  obtain ⟨xs,a,pa⟩:=first_group_packet (patternHead L) L.u L.v (.marker L.i) L.c (.padding L.w)
    L.AP init e.step finish ns adj.distinct (by rw [nsLabs]; exact fun h=> fresh (List.mem_of_mem_take h))
    word bits.1 bits.2 ann
  have has:=training_prefix_spells (seededF ω) (rawStr P) (rawStr T) (j+1) hj
  have dne : D.P≠[] := by intro eqn; change D.P.head?.map ParseTree.leaves=_ at has; simp [eqn] at has
  obtain ⟨b,bs,dd⟩:=List.exists_cons_of_ne_nil dne
  have canonical : levelTrace (D.P.map lemma92OnlinePatternPromotion_pf) (D.stackP.flatMap nodeItems)=nodeEvents (lemma92OnlinePatternPromotion_pf b)++patternTail D := by
    simp [patternTail,levelTrace,dd,lemma92OnlinePatternPromotion_pf,List.append_assoc] <;> rfl
  have consumed : pre.filterMap LevelEvent.done?=seen := by rw [show pre=levelTrace ns [] from rfl,trace_completions,word]
  have after:=resume_after_parent L.u L.v (.marker L.i) (patternHead L) L.c (.padding L.w) init e.step finish pre rest
    consumed xs a pa (lemma92OnlinePatternPromotion_pf b) (patternTail D) (complete.trans canonical)
  have replay:=replay_parents L.u L.v (.marker L.i) L.c (.padding L.w) false init e.step finish pre
  change (reader pre).1.filterMap LevelEvent.done?=
    (reader ((pre.filterMap LevelEvent.done?).map LevelEvent.done)).1.filterMap LevelEvent.done? at replay
  change (reader pre).1=xs.map LevelEvent.leaf++[.done a] at pa
  rw [consumed,pa] at replay
  change _=(reader (seen.map LevelEvent.done)).1.filterMap LevelEvent.done? at replay
  have only : (reader (seen.map LevelEvent.done)).1.filterMap LevelEvent.done?=[a] := by
    simpa [LevelEvent.done?,List.filterMap_map,Function.comp_def] using replay.symm
  refine Prod.ext ?_ after.2
  change (((reader (seen.map LevelEvent.done)).1.filterMap LevelEvent.done?).head?.map Prod.fst).getD default=_
  rw [only]
  have headD : patternHead D=b.label := by
    simp [patternHead,labels,dd,List.getD_eq_getElem?_getD]
  exact after.1.trans headD.symm

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingProbeArrival -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof OnlineReport ImplementationProof

private theorem lemma92TrainingProbeArrival_unlocked_start (q : Probe) (xs : List Label)
    (final : (xs.foldl probeRead q).locked=false) : q.locked=false := by
  cases q with
  | first | symbol _ | counting _ _ _ => rfl
  | fixed h u c v =>
    have stays : xs.foldl probeRead (.fixed h u c v)=.fixed h u c v := by
      clear final
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    rwa [stays] at final

theorem terminal_probe_prefix_unlocked {σ p : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (a : ZMod p) (pre rest : List (LevelEvent LeafItem Label)) :
    let B := seededBuild P T seed
    let L := lvl B (topIndex B)
    patternTail L=pre++rest →
      ((pre.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))).locked=false := by
  intro B L split
  let es := patternTail L
  let head := Probe.symbol (patternHead L)
  obtain ⟨no,_,mode⟩ := discover_terminal a (seededF seed) (rawStr P) (rawStr T)
  have result := congrArg Prod.fst (discoverDigest_end a head (0,0) es no)
  change (discoverDigest a head (0,0) es).1.1=(es.filterMap LevelEvent.done?).foldl probeRead head at result
  change (discoverDigest a head (0,0) es).1.1=(if L.c=0 then .symbol (patternHead L)
    else .counting (patternHead L) (terminalSymbol L) L.c) at mode
  have active : ((es.filterMap LevelEvent.done?).foldl probeRead head).locked=false := by
    rw [←result,mode]
    split <;> rfl
  change ((patternTail L).filterMap LevelEvent.done? |>.foldl probeRead head).locked=false at active
  rw [split,List.filterMap_append,List.foldl_append] at active
  exact lemma92TrainingProbeArrival_unlocked_start _ _ active

end ExactPatternStream.MachineProof
end

/- Stage.TrainingTerminalSink -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport SoundProof ImplementationProof

private theorem lemma92TrainingTerminalSink_unlocked_before_discovery {I : Type} (pre rest unread : List (LevelEvent I Label))
    (q : Probe) (start : q.locked=false) (stops : (discoverEvents q (pre++rest)).2=some unread)
    (after : unread.length < rest.length) : ((pre.filterMap LevelEvent.done?).foldl probeRead q).locked=false := by
  induction pre generalizing q with
  | nil => exact start
  | cons e pre ih =>
    cases e with
    | leaf _ => exact ih q start stops
    | done x =>
      let next := probeRead q x
      by_cases lock : next.locked=true
      · have same : pre++rest=unread := Option.some.inj (by
          simpa only [List.cons_append,discoverEvents,show (probeRead q x).locked=true from lock,
            if_true] using stops)
        have len := congrArg List.length same
        simp only [List.length_append] at len
        omega
      · have active : next.locked=false := Bool.eq_false_iff.mpr lock
        apply ih next active
        simpa only [List.cons_append,discoverEvents,show (probeRead q x).locked=false from active,
          Bool.false_eq_true,if_false] using stops

theorem training_stage_event_domain {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) (reach : j≤ topIndex (seededBuild P T seed))
    (pre rest : List (LevelEvent LeafItem Label)) (e : LevelEvent LeafItem Label) :
    let B := seededBuild P T seed
    let L := lvl B j
    trainingStageTrace B j=pre++e::rest →
      (∃ remaining,patternTail L=pre++e::remaining) ∧
      ((pre.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))).locked=false := by
  intro B L split
  by_cases top : j=topIndex B
  · subst j
    have same : patternTail L=pre++e::rest := by simpa [trainingStageTrace] using split
    exact ⟨⟨rest,same⟩,terminal_probe_prefix_unlocked P T seed a pre (e::rest) same⟩
  · let es := patternTail L
    let unread := unreadAfter L
    let extra := es.drop (es.length-unread.length)
    have short : es.take (es.length-unread.length)=pre++e::rest := by
      simpa only [trainingStageTrace,if_neg top] using split
    have full : es=pre++e::(rest++extra) := by
      calc
        es = es.take (es.length-unread.length) ++ extra := (List.take_append_drop ..).symm
        _ = _ := by rw [short]; simp only [List.append_assoc,List.cons_append]
    have length := congrArg List.length short
    simp only [List.length_take,List.length_append,List.length_cons] at length
    have later : unread.length<(e::(rest++extra)).length := by
      simp only [extra,List.length_append,List.length_cons,List.length_drop]
      omega
    let head := Probe.symbol (patternHead L)
    have active : j< topIndex B := lt_of_le_of_ne reach top
    have correct := learn_probe a P T seed j active
    have proj := discoverDigest_probe a head (0,0) es
    have stops : (discoverEvents head es).2=some unread := by
      rw [←proj]
      exact congrArg Prod.snd correct
    rw [full] at stops
    exact ⟨⟨rest++extra,full⟩,lemma92TrainingTerminalSink_unlocked_before_discovery pre _ unread head rfl stops later⟩

private theorem lemma92TrainingTerminalSink_stopping_completion {I : Type} (es unread : List (LevelEvent I Label)) (q : Probe)
    (stops : (discoverEvents q es).2=some unread) :
    ∃ before x, es=before++(.done x::unread) ∧
      probeRead ((before.filterMap LevelEvent.done?).foldl probeRead q) x=(discoverEvents q es).1 := by
  induction es generalizing q with
  | nil => cases stops
  | cons event es ih =>
    cases event with
    | leaf item =>
      obtain ⟨before,x,shape,state⟩ := ih q stops
      exact ⟨.leaf item::before,x,congrArg (List.cons _) shape,state⟩
    | done x =>
      by_cases lock : (probeRead q x).locked=true
      · have endAt : es=unread := Option.some.inj (by simpa only [discoverEvents,lock,if_true] using stops)
        exact ⟨[],x,congrArg (List.cons _) endAt,by simp [discoverEvents,lock]⟩
      · have next : (discoverEvents (probeRead q x) es).2=some unread := by
          simpa only [discoverEvents,if_neg lock] using stops
        obtain ⟨before,y,shape,state⟩ := ih _ next
        exact ⟨.done x::before,y,congrArg (List.cons _) shape,
          by simpa only [LevelEvent.done_cons_done,List.foldl_cons,discoverEvents,if_neg lock] using state⟩

theorem promoting_stage_last {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let B := seededBuild P T seed
    let L := lvl B j
    ∃ before incoming, trainingStageTrace B j=before++[.done incoming] ∧
      patternTail L=before++(.done incoming::unreadAfter L) ∧
      probeRead ((before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))) incoming=
        .fixed (patternHead L) L.u L.c L.v := by
  intro B L
  let head := Probe.symbol (patternHead L)
  have hash := learn_probe a P T seed j live
  have report : discoverEvents head (patternTail L)=(.fixed (patternHead L) L.u L.c L.v,some (unreadAfter L)) := by
    rw [←discoverDigest_probe a head (0,0) (patternTail L)]
    change discoverDigest a head (0,0) (patternTail L)=_ at hash
    rw [hash]
  obtain ⟨before,x,shape,state⟩ := lemma92TrainingTerminalSink_stopping_completion (patternTail L) (unreadAfter L) head (congrArg Prod.snd report)
  refine ⟨before,x,?_,shape,state.trans (congrArg Prod.fst report)⟩
  change (if j=topIndex B then patternTail L else (patternTail L).take ((patternTail L).length-(unreadAfter L).length))=_
  rw [if_neg live.ne,shape]
  have join : before++(.done x::unreadAfter L)=(before++[.done x])++unreadAfter L := by simp
  rw [join,List.length_append,Nat.add_sub_cancel,List.take_left]

end ExactPatternStream.MachineProof
end

/- Stage.PromotionReset -/
section
namespace ExactPatternStream.ImplementationProof

private theorem lemma92PromotionReset_repeat_symbol {I D B : Type} (u v marker : Label) (different : u≠v) (c : ℕ) (item : I)
    (init : D) (step : D→Label→D) (finish : D→B) (q : TriggerState c) (r n : ℕ)
    (d : D) (bit : Bool) (tail : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish q (n+r) (d,bit)
      (List.replicate n (.done u)++tail)=
    fusedRead u v marker c item init step finish ((fun z=> triggerRead u c z u)^[n] q) r
      (((fun z=> step z u)^[n]) d,if n=0 then bit else false) tail := by
  have miss (s : TriggerState c) : triggerHit u v c s u=false := by simp [triggerHit,different]
  induction n generalizing q d bit with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,show n+1+r=(n+r)+1 by omega]
    rw [fusedRead,miss]
    change fusedRead u v marker c item init step finish (triggerRead u c q u) (n+r)
      (step d u,false) (List.replicate n (.done u)++tail)=_
    rw [ih]
    simp [Function.iterate_succ_apply]

theorem promotion_reset {I D B : Type} (head u v marker : Label) (c : ℕ) (pos : 0< c)
    (different : u≠v) (item : I) (init : D) (step : D→Label→D) (finish : D→B)
    (tail : List (LevelEvent I Label)) :
    let trigger:=((fun q=> triggerRead u c q u)^[c]) (triggerRead u c (triggerStart c false) head)
    let source:=((fun q=> step q u)^[c]) (step init head)
    fusedRead u v marker c item init step finish (triggerStart c false) (c+1) (init,false)
      (.done head :: (List.replicate c (.done u) ++ .done v :: tail)) =
      .done (finish (step source v),triggerHit u v c trigger v) ::
        fusedRead u v marker c item init step finish (0,alphaOf v) (c+1) (init,false) tail := by
  have h0 : triggerHit u v c (triggerStart c false) head=false := by
    simp [triggerHit,triggerStart,Nat.not_le.mpr pos]
  have reset (s : TriggerState c) : triggerRead u c s v=(0,alphaOf v) := by
    simp [triggerRead,Ne.symm different]
  let q:=triggerRead u c (triggerStart c false) head
  let q':=((fun z=> triggerRead u c z u)^[c]) q
  let z:=((fun s=> step s u)^[c]) (step init head)
  have copies:=lemma92PromotionReset_repeat_symbol u v marker different c item init step finish q 0 c (step init head) false
    (.done v::tail)
  simp only [Nat.add_zero,ite_self] at copies
  dsimp only
  rw [fusedRead,h0]
  change fusedRead u v marker c item init step finish q c (step init head,false)
    (List.replicate c (.done u)++ .done v ::tail)=_
  rw [copies]
  change fusedRead u v marker c item init step finish q' 0 (z,false) (.done v::tail)=
    .done (finish (step z v),triggerHit u v c q' v) :: _
  rw [fusedRead,reset]
  cases h : triggerHit u v c q' v <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.ReaderLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

private theorem lemma92ReaderLane_packet_map_reader (item : I) {D : Type} (p : FusedPacket D Label) :
    (p.events item).map (LevelEvent.mapDone Prod.fst)=
    List.replicate p.padding (.leaf item)++(p.complete.map Prod.fst).toList.map LevelEvent.done := by
  cases p with
  | mk n x r d => cases x <;> simp [FusedPacket.events,LevelEvent.mapDone]

theorem reader_lane {D : Type} (u v marker : Label) (c : ℕ) (item : I)
    (init : D) (step : D→Label→D) (finish : D→Label)
    (q : TriggerState c) (r : ℕ) (d : D) (bit : Bool) (es : List (LevelEvent I Label)) :
    (events singleFlat (readerStage u v marker c item init step finish (packReader q r d)) es).2=
      (fusedRead u v marker c item init step finish q r (d,bit) es).map (LevelEvent.mapDone Prod.fst) := by
  induction es generalizing q r d bit with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      simpa only [events,singleFlat,fusedRead,List.map_cons,LevelEvent.mapDone,List.singleton_append] using
        congrArg (List.cons (LevelEvent.leaf (α:=Label) x)) (ih q r d bit)
    | done a =>
      let p:=fusedPacket c init step finish marker a (triggerHit u v c q a) r d
      let q':=triggerRead u c q a
      have decode : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
        Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
      simp only [events,singleFlat,readerStage,packReader,decode,Prod.mk.eta,
        fusedRead,List.map_append,lemma92ReaderLane_packet_map_reader]
      exact congrArg (_ ++ ·) (ih q' p.remaining p.state.1 p.state.2)

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionLane -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem install_after_discovery {D I : Type} (h u v marker : Label) (c : ℕ) (pos : 0< c)
    (hne : u≠v) (item : I) (init : D) (step : D→Label→D) (finish : D→Label)
    (tail : List (LevelEvent I Label)) :
    let word:=([h]++List.replicate c u)++[v]
    let start:=runLevel u v marker c item false init step finish
    let first:=((start (word.map LevelEvent.done)).1.filterMap LevelEvent.done?).head?.map Prod.fst
    first=some (discoveryParent finish step init h u c v) ∧
      (resumeAfter u v marker c item false init step finish word tail).1.map (LevelEvent.mapDone Prod.fst)=
        (events singleFlat (discoveryLane u v marker c item init step finish) tail).2 := by
  let word:=([h]++List.replicate c u)++[v]
  let pre:List (LevelEvent I Label):=word.map LevelEvent.done
  let start:=runLevel u v marker c item false init step finish
  let bit:=triggerHit u v c (((fun q=> triggerRead u c q u)^[c]) (triggerRead u c (triggerStart c false) h)) v
  let parent:=discoveryParent finish step init h u c v
  let next:=fusedRead u v marker c item init step finish (0,alphaOf v) (c+1) (init,false)
  have run (xs : List (LevelEvent I Label)) : (start (pre++xs)).1 = .done (parent,bit) :: next xs := by
    rw [show (start (pre++xs)).1=_ from (fused_level u v marker c item false init step finish _).symm]
    simpa [pre,word,List.append_assoc,parent,discoveryParent,bit,next] using
      promotion_reset h u v marker c pos hne item init step finish xs
  have single : (start pre).1=[.done (parent,bit)] := by simpa [next,fusedRead] using run []
  have seen : pre.filterMap LevelEvent.done?=word := by
    simp [pre,LevelEvent.done?,List.filterMap_map,Function.comp_def]
  have cut:=congrArg Prod.fst (resume_exact u v marker c item false init step finish pre tail)
  change (start (pre++tail)).1=(start pre).1++(resumeAfter _ _ _ _ _ _ _ _ _ _ _).1 at cut
  rw [seen,run,single,List.singleton_append] at cut
  have suffix:=List.cons.inj cut |>.2
  refine ⟨?_,?_⟩
  · change (((start pre).1.filterMap LevelEvent.done?).head?.map Prod.fst)=some parent
    rw [single];rfl
  · rw [←suffix]
    exact (reader_lane u v marker c item init step finish (0,alphaOf v) (c+1) init false tail).symm

end ExactPatternStream.ImplementationProof
end

/- Stage.FlatLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

private theorem lemma92FlatLane_unpack_work {b : ℕ} (d : Fin b→Bool) :
    (fun j : Fin b => (List.ofFn d).getD j.val false)=d := by
  funext j
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,j.isLt]

private theorem lemma92FlatLane_packet_map (item : I) {D : Type} (p : FusedPacket D Label) :
    (p.events item).map (LevelEvent.mapDone Prod.fst)=
    List.replicate p.padding (.leaf item)++(p.complete.map Prod.fst).toList.map LevelEvent.done := by
  cases p with
  | mk n x r d => cases x <;> simp [FusedPacket.events,LevelEvent.mapDone]

theorem flat_lane {b : ℕ} (u v marker : Label) (c : ℕ) (item : I)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (q : TriggerState c) (r : ℕ) (d : Fin b→Bool) (bit : Bool) (es : List (LevelEvent I Label)) :
    (events singleFlat (laneStage u v marker c item init step finish (packLane q r d)) es).2=
      (fusedRead u v marker c item init step finish q r (d,bit) es).map (LevelEvent.mapDone Prod.fst) := by
  induction es generalizing q r d bit with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      simpa only [events,singleFlat,fusedRead,List.map_cons,LevelEvent.mapDone,List.singleton_append] using
        congrArg (List.cons (LevelEvent.leaf (α:=Label) x)) (ih q r d bit)
    | done a =>
      let p:=fusedPacket c init step finish marker a (triggerHit u v c q a) r d
      let q':=triggerRead u c q a
      have decode : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
        Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
      simp only [events,singleFlat,laneStage,packLane,decode,Prod.mk.eta,lemma92FlatLane_unpack_work,
        fusedRead,List.map_append,lemma92FlatLane_packet_map]
      exact congrArg (_ ++ ·) (ih q' p.remaining p.state.1 p.state.2)

end ExactPatternStream.ImplementationProof
end

/- Stage.CanonicalTrainingInstaller -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem canonical_install_replay {σ m : ℕ} (seed : Seeds σ m) (n : ℕ)
    (row : LearnedRow) (positive : 0 < row.count) (different : row.symbol ≠ row.next)
    (tail : List TextEvent) :
    let installed := canonicalRowInstaller seed n row
    let spec := promotePattern seed n row.index row.width row.count row.head row.symbol row.next tail
    installed.2 = spec.1 ∧ flatSequence [installed.1] tail = spec.2 := by
  let e := canonicalParent σ m row.index row.count n row.symbol row.next
  let init := e.init (levelSeed seed row.index ((row.count+2)*levelBits σ m row.index))
  let finish (d : Fin e.bits→Bool) :=
    let out := e.out d
    Label.node out.1 out.2.1 out.2.2
  let item := (LeafItem.padding row.width)
  let marker := Label.marker row.index
  let q : TriggerState row.count := (0,alphaOf row.next)
  obtain ⟨head,suffix⟩ := install_after_discovery row.head row.symbol row.next marker row.count
    positive different item init e.step finish tail
  unfold canonicalRowInstaller promotePattern
  dsimp only
  constructor
  · change discoveryParent finish e.step init row.head row.symbol row.count row.next = _
    rw [show (((runLevel row.symbol row.next marker row.count item false init e.step finish
        ((([row.head]++List.replicate row.count row.symbol)++[row.next]).map LevelEvent.done)).1.filterMap
            LevelEvent.done?).head?.map Prod.fst) = _ from head]
    rfl
  · change (events singleFlat (laneStage row.symbol row.next marker row.count item init e.step finish
      (packLane q (row.count+1) init)) tail).2 = _
    rw [flat_lane (bit:=false)]
    rw [suffix]
    exact (reader_lane row.symbol row.next marker row.count item init e.step finish
      q (row.count+1) init false tail).symm

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixRows -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem batch_training_rows {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (fuel j : ℕ) (reach : j≤ topIndex (seededBuild P T seed))
    (cap : topIndex (seededBuild P T seed)≤ j+fuel) (rows : List LearnedRow) :
    let B := seededBuild P T seed
    let L := lvl B j
    let z := batchTraining (canonicalRowInstaller seed T.length) a fuel L.i L.w rows
      (.symbol (patternHead L)) (0,0) (patternTail L)
    z.rows=rows++(List.range' j (topIndex B-j)).map (fun i=> hierarchyRow (lvl B i)) := by
  let B := seededBuild P T seed
  change j≤ topIndex B at reach
  change topIndex B≤ j+fuel at cap
  let install := canonicalRowInstaller seed T.length
  let D := lvl B (topIndex B)
  change (batchTraining install a fuel (lvl B j).i (lvl B j).w rows
    (.symbol (patternHead (lvl B j))) (0,0) (patternTail (lvl B j))).rows=rows++
      (List.range' j (topIndex B-j)).map (fun i=> hierarchyRow (lvl B i))
  induction fuel generalizing j rows with
  | zero =>
    have eqn : j=topIndex B := by omega
    subst j
    simp [batchTraining]
  | succ f ih =>
    by_cases atTop : j=topIndex B
    · subst j
      have done := (discover_terminal a (seededF seed) (rawStr P) (rawStr T)).1
      change (discoverDigest a (.symbol (patternHead D)) (0,0) (patternTail D)).2=none at done
      change (batchTraining install a (f+1) D.i D.w rows (.symbol (patternHead D)) (0,0)
        (patternTail D)).rows=_
      simp [batchTraining,done]
    · let L := lvl B j
      let N := lvl B (j+1)
      let row : LearnedRow := ⟨L.i,L.w,patternHead L,L.u,L.c,L.v⟩
      have active : j< topIndex B := by omega
      have probe := learn_probe a P T seed j active
      change discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)=
        ((.fixed (patternHead L) L.u L.c L.v,(0,0)),some (unreadAfter L)) at probe
      have adj := adjacent (seededF seed) (rawStr P) (rawStr T) j active
      have pos := (discovered_at_level (seededF seed) (rawStr P) (rawStr T) j active).1
      obtain ⟨head,tail⟩ := canonical_install_replay seed T.length row pos adj.distinct (unreadAfter L)
      have promote := learn_promote P T seed hm hmn hn j active
      change promotePattern seed T.length L.i L.w L.c (patternHead L) L.u L.v (unreadAfter L)=
        (patternHead N,patternTail N) at promote
      have head' : (install row).2=patternHead N := head.trans (congrArg Prod.fst promote)
      have tail' : flatSequence [(install row).1] (unreadAfter L)=patternTail N :=
        tail.trans (congrArg Prod.snd promote)
      have idx : L.i+1=N.i := by
        have i := (dimensions (seededF seed) (rawStr P) (rawStr T) j active.le).1
        have next := (dimensions (seededF seed) (rawStr P) (rawStr T) (j+1) active).1
        exact (congrArg (·+1) i).trans next.symm
      have width : L.w*(L.c+2)=N.w := adj.next.width.symm
      change (batchTraining install a (f+1) L.i L.w rows (.symbol (patternHead L))
        (0,0) (patternTail L)).rows=_
      simp only [batchTraining,probe]
      change (batchTraining install a f (L.i+1) (L.w*(L.c+2)) (rows++[row])
        (.symbol (install row).2) (0,0) (flatSequence [(install row).1] (unreadAfter L))).rows=_
      rw [idx,width,head',tail',ih (j+1) (rows++[row]) active (by omega)]
      rw [show topIndex B-j=(topIndex B-(j+1))+1 by omega, List.range'_succ]
      simp [row,hierarchyRow,L,List.append_assoc]

theorem full_training_rows {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) :
    let B := seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let z := afterTraining ((P.map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial)
    z.rows=(List.range (topIndex B)).map (fun i=> hierarchyRow (lvl B i)) := by
  intro B initial z
  let L := lvl B 0
  have root : L.i=0 ∧ L.w=1 ∧ L.P=.base .guard false::(rawStr P).map (fun x=> ParseTree.base (.sym x) true)
      ∧ L.stackP=[] := by
    dsimp only [L,B,seededBuild,build]
    rw [buildFrom]
    dsimp only
    split_ifs <;> exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨at0,w1,pat,stack⟩ := root
  have hd : patternHead L=.guard := by simp [patternHead,pat,labels,ParseTree.label,List.getD_eq_getElem?_getD]
  have tail : patternTail L=rawEvents P := by
    simp [patternTail,pat,stack,levelTrace,nodeEvents,rawEvents,nodeItems,rawStr,ParseTree.label,
      List.flatMap_map,Function.comp_def]
  have cap := (dimensions (seededF seed) (rawStr P) (rawStr T) 0 (Nat.zero_le _)).2.1
  have fromRoot := batch_training_rows P T seed a hm hmn hn (P.length+2) 0 (Nat.zero_le _)
    (by simpa [seededBuild,rawStr] using cap) []
  change (batchTraining (canonicalRowInstaller seed T.length) a (P.length+2) L.i L.w []
    (.symbol (patternHead L)) (0,0) (patternTail L)).rows=[]++
    (List.range' 0 (topIndex B-0)).map (fun i=> hierarchyRow (lvl B i)) at fromRoot
  rw [at0,w1,hd,tail] at fromRoot
  dsimp only [z]
  rw [training_one_pass]
  change (batchTraining (canonicalRowInstaller seed T.length) a (P.length+2) 0 1 []
    (.symbol .guard) (0,0) (trainingWords (P.map Fin.val))).rows=_
  simpa only [at0,w1,hd,tail,trainingWords,rawEvents,List.flatMap_map,Function.comp_def,
    Nat.sub_zero,List.nil_append,List.range_eq_range'] using fromRoot

theorem training_tick_rows_prefix {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (c : TrainingState S p) (x : ℕ) :
    (afterTraining c).rows <+: (afterTraining (trainingTick install a c x)).rows := by
  cases c with
  | finished v => exact List.prefix_refl _
  | reading fs rows t =>
    change rows <+: (afterTraining (trainingTick install a (.reading fs rows t) x)).rows
    simp only [trainingTick]
    split
    · split <;> simp only [afterTraining] <;> first | exact List.prefix_append .. | exact List.prefix_refl _
    · exact List.prefix_refl _

theorem training_rows_prefix {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (c : TrainingState S p) (xs : List ℕ) :
    (afterTraining c).rows <+: (afterTraining (xs.foldl (trainingTick install a) c)).rows := by
  induction xs generalizing c with
  | nil => exact List.prefix_refl _
  | cons x xs ih => exact (training_tick_rows_prefix install a c x).trans (ih _)

theorem public_prefix_rows {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) :
    let B := seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state := ((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    (afterTraining state).rows <+: (List.range (topIndex B)).map (fun i=> hierarchyRow (lvl B i)) := by
  intro B initial state
  have h:=training_rows_prefix (canonicalRowInstaller seed T.length) a state ((P.drop j).map Fin.val)
  have join : ((P.take j).map Fin.val)++((P.drop j).map Fin.val)=P.map Fin.val := by
    rw [←List.map_append,List.take_append_drop]
  rw [←full_training_rows P T seed a hm hmn hn]
  simpa only [state,←List.foldl_append,join] using h

theorem public_lock_identity {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (old : List LearnedRow) (row : LearnedRow) :
    let B:=seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    (afterTraining state).rows=old++[row] →
      old.length< topIndex B ∧ row=hierarchyRow (lvl B old.length) := by
  intro B initial state lock
  have found := public_prefix_rows P T seed a hm hmn hn j
  change (afterTraining state).rows <+: (List.range (topIndex B)).map (fun i=> hierarchyRow (lvl B i)) at found
  rw [lock] at found
  have size:=found.length_le
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] at size
  have active : old.length< topIndex B:=by omega
  have last : (old++[row])[old.length]?=some row:=by simp
  obtain ⟨rest,eq⟩:=found
  have atLast:=congrArg (fun rows : List LearnedRow=> rows[old.length]?) eq
  simp only [List.getElem?_append_left (show old.length<(old++[row]).length by simp),last,
    List.getElem?_map, List.getElem?_range active,Option.map_some] at atLast
  exact ⟨active,Option.some.inj atLast⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixLock -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TrainingPrefixLock_packet_size {I S : Type} (fs : List (FlatStage I S)) (carry : Option Label) :
    (packetSweep fs carry).1.length=fs.length := by
  induction fs generalizing carry with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some v => simp only [packetSweep,List.length_cons,ih]

private theorem lemma92TrainingPrefixLock_sink_lock {p : ℕ} (a : ZMod p) (es : List TextEvent) (q : ProbeAcc p)
    (valid : q.2.2=true → q.1.locked=true) :
    (es.foldl (trainSink a) q).2.2=true → (es.foldl (trainSink a) q).1.locked=true := by
  induction es generalizing q with
  | nil => exact valid
  | cons e es ih =>
    apply ih
    cases e with
    | leaf x => exact valid
    | done x => exact id

theorem train_sweep_lock {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :
    let result:=trainSweep a fs q d x
    result.1.length=fs.length ∧ (result.2.2.2=true →
      ∃ h u c v,result.2.1=.fixed h u c v) := by
  unfold trainSweep
  rw [packet_sweep]
  refine ⟨lemma92TrainingPrefixLock_packet_size ..,?_⟩
  intro locked
  have valid:=lemma92TrainingPrefixLock_sink_lock a _ (q,patternStep a d (some (.one (.sym x))),false) (by simp) locked
  generalize hh : (List.foldl (trainSink a) _ _).1=mode at valid ⊢
  cases mode <;> simp [Probe.locked] at valid ⊢

private theorem lemma92TrainingPrefixLock_sweep_flag {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (openProbe : q.locked=false) :
    let r:=trainSweep a fs q d x
    r.2.1.locked=r.2.2.2 := by
  have fold (es : List TextEvent) (acc : ProbeAcc p) (ok : acc.1.locked=acc.2.2) :
      (es.foldl (trainSink a) acc).1.locked=(es.foldl (trainSink a) acc).2.2 := by
    induction es generalizing acc with
    | nil => exact ok
    | cons e es ih =>
      apply ih
      cases e with
      | leaf _ => exact ok
      | done _ => rfl
  unfold trainSweep
  rw [packet_sweep]
  exact fold _ _ openProbe

theorem training_tick_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    {m used : ℕ} {state : TrainingState S p} (live : LiveTraining m used state) (x : ℕ)
    (bound : used< m) : LiveTraining m (used+1) (trainingTick install a state x) := by
  obtain ⟨fs,rows,top,rfl,size,index,fuel,prior,openProbe⟩:=live
  have ready:=train_sweep_lock a fs top.probe top.digest x
  let res:=trainSweep a fs top.probe top.digest x
  change res.1.length=fs.length ∧ (res.2.2.2=true → _) at ready
  by_cases hit : res.2.2.2=true
  · obtain ⟨h,u,c,v,mode⟩:=ready.2 hit
    change res.2.1=.fixed h u c v at mode
    obtain ⟨left,remaining⟩ : ∃ left,top.fuel=left+1 := ⟨top.fuel-1,by omega⟩
    simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_true,remaining,mode]
    refine ⟨_,_,_,rfl,?_,?_,?_,?_,rfl⟩ <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  · simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_false]
    exact ⟨_,_,_,rfl,ready.1.trans size,index,fuel,by omega,(lemma92TrainingPrefixLock_sweep_flag a fs top.probe top.digest x openProbe).trans (Bool.eq_false_iff.mpr hit)⟩

private theorem lemma92TrainingPrefixLock_fold_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (m : ℕ) (xs : List ℕ) (used : ℕ) (state : TrainingState S p) (live : LiveTraining m used state)
    (bound : used+xs.length≤ m) : LiveTraining m (used+xs.length) (xs.foldl (trainingTick install a) state) := by
  induction xs generalizing used state with
  | nil => simpa using live
  | cons x xs ih =>
    simp only [List.length_cons] at bound ⊢
    simpa only [List.foldl_cons,Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using
      ih (used+1) _ (training_tick_live install a live x (by omega)) (by omega)

theorem public_training_live {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (j : ℕ) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    LiveTraining P.length (min j P.length) state := by
  intro initial state
  have start : LiveTraining P.length 0 initial := ⟨[],[],_,rfl,rfl,rfl,by simp,by simp,rfl⟩
  simpa only [state,List.length_map,List.length_take,Nat.zero_add] using
    lemma92TrainingPrefixLock_fold_live (canonicalRowInstaller seed T.length) a P.length ((P.take j).map Fin.val) 0 initial start (by simp)

theorem public_sweep_lock {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow)
    (top : TopRegisters p) :
    let B:=seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let tick:=trainingTick (canonicalRowInstaller seed T.length) a
    let state:=((P.take j).map Fin.val).foldl tick initial
    let r:=trainSweep a fs top.probe top.digest P[j].val
    let L:=lvl B top.index
    state=.reading fs rows top → r.2.2.2=true →
      top.index< topIndex B ∧ top.width=L.w ∧
      r.2.1=.fixed (patternHead L) L.u L.c L.v ∧ 0< top.fuel := by
  intro B initial tick state r L atRead hit
  obtain ⟨fs',rows',top',he,_,index,fuel,bound,_⟩:=public_training_live P T seed a j
  change state=.reading fs' rows' top' at he
  rw [atRead] at he
  cases he
  obtain ⟨h,u,c,v,mode⟩:=(train_sweep_lock a fs top.probe top.digest P[j].val).2 hit
  let row : LearnedRow := ⟨top.index,top.width,h,u,c,v⟩
  have room : 0< top.fuel:=by omega
  have next : (afterTraining (((P.take (j+1)).map Fin.val).foldl tick initial)).rows=rows++[row] := by
    rw [List.take_succ_eq_append_getElem hj,List.map_append,List.foldl_append]
    change (afterTraining (tick state P[j].val)).rows=_
    rw [atRead]
    change r.2.1=.fixed h u c v at mode
    obtain ⟨left,fl⟩ : ∃ f,top.fuel=f+1:=⟨top.fuel-1,by omega⟩
    simp only [tick,trainingTick,←show r=trainSweep a fs top.probe top.digest P[j].val from rfl,
      hit,if_true,fl,mode,afterTraining,row]
  obtain ⟨active,matchRow⟩:=public_lock_identity P T seed a hm hmn hn (j+1) rows row next
  rw [←index] at active matchRow
  have width:=congrArg LearnedRow.width matchRow
  have head:=congrArg LearnedRow.head matchRow
  have ueq:=congrArg LearnedRow.symbol matchRow
  have count:=congrArg LearnedRow.count matchRow
  have veq:=congrArg LearnedRow.next matchRow
  change h=patternHead L at head
  change u=L.u at ueq
  change c=L.c at count
  change v=L.v at veq
  exact ⟨active,width,by simpa only [head,ueq,count,veq] using mode,room⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixInput -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

private theorem lemma92TrainingPrefixInput_last_probe {h u v x : Label} {c : ℕ} {q : Probe}
    (active : q.locked=false) (done : probeRead q x=.fixed h u c v) :
    q=.counting h u c ∧ x=v := by
  cases q with
  | first => cases done
  | symbol _ => cases done
  | fixed _ _ _ _ => cases active
  | counting h' u' c' =>
    simp only [probeRead] at done
    split at done
    · contradiction
    · cases done; exact ⟨rfl,rfl⟩

private theorem lemma92TrainingPrefixInput_packet_last {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :
    let r:=trainSweep a fs q d x
    r.2.2.2=true → ∃ incoming,(packetSweep fs (some (.raw x))).2.parent=some incoming ∧
      r.2.1=probeRead q incoming := by
  have leaves (items : List LeafItem) (d' : ℕ×ZMod p) :
      (items.map LevelEvent.leaf).foldl (trainSink a) (q,d',false)=
        (q,items.foldl (fun e y=> patternStep a e (some y)) d',false) := by
    induction items generalizing d' with
    | nil => rfl
    | cons y ys ih => exact ih _
  unfold trainSweep
  rw [packet_sweep]
  generalize packetSweep fs (some (.raw x))=packet
  obtain ⟨lanes,items,par⟩:=packet
  cases par with
  | none => simp [TopPacket.trace,leaves]
  | some z => simp [TopPacket.trace,leaves,List.foldl_append,trainSink]

theorem public_lock_callback_inputs {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let B:=seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let r:=trainSweep a fs top.probe top.digest P[j].val
    let L:=lvl B top.index
    state=.reading fs rows top → r.2.2.2=true →
      top.index< topIndex B ∧ top.width=L.w ∧ 0< top.fuel ∧
      ∀ before incoming, trainingStageTrace B top.index=before++[.done incoming] →
        (packetSweep fs (some (.raw P[j].val))).2.parent=some incoming ∧
        top.probe=(before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L)) := by
  intro B initial state r L atRead hit
  obtain ⟨live,width,fixed,fuel⟩:=public_sweep_lock P T seed a hm mn twice j hj fs rows top atRead hit
  obtain ⟨fs',rows',top',here,_,_,_,_,unlocked⟩:=public_training_live P T seed a j
  change state=.reading fs' rows' top' at here
  rw [atRead] at here
  cases here
  obtain ⟨actual,par,mode⟩:=lemma92TrainingPrefixInput_packet_last a fs top.probe top.digest P[j].val hit
  obtain ⟨preProbe,actualLabel⟩:=lemma92TrainingPrefixInput_last_probe unlocked (mode.symm.trans fixed)
  refine ⟨live,width,fuel,?_⟩
  intro before incoming trace
  obtain ⟨es,label,shape,tail,disc⟩:=promoting_stage_last P T seed a top.index live
  have same : before++[.done incoming]=es++[.done label]:=trace.symm.trans shape
  obtain ⟨rfl,endEq⟩:=List.append_inj same (by simpa using congrArg List.length same)
  have identical : incoming=label:=by simpa using endEq
  subst label
  have openBefore:=(training_stage_event_domain P T seed a top.index live.le before [] (.done incoming) trace).2
  obtain ⟨canonicalProbe,canonicalLabel⟩:=lemma92TrainingPrefixInput_last_probe openBefore disc
  exact ⟨(actualLabel.trans canonicalLabel.symm) ▸ par,preProbe.trans canonicalProbe.symm⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePublicLock -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem public_prefix_lock_handoff {σ w pr : ℕ} [NeZero pr] {P T : List (Fin σ)}
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    {Q : Program} {callback dispatch K : ℕ} {ω : Tape w} {s : Seeds σ P.length × ZMod pr}
    (gate : PublicLockHandoff P T Q callback dispatch K ω s) :
    PublicPrefixLockHandoff P T Q callback dispatch K ω s := by
  let seed:=s.1
  intro atInput earlier fs rows top prior lock i idx j L D c payload initial
    here data width budget within cursor unit probe packet
  obtain ⟨live,wid,fuel,agree⟩:=public_lock_callback_inputs P T seed s.2 hm mn twice atInput earlier fs rows top prior lock
  rw [idx] at live wid agree
  obtain ⟨b,v,trace,advance⟩:=gate i live c (top.fuel-1) payload initial here data (width.trans (congrArg _ wid))
    (by simpa only [Nat.sub_add_cancel fuel] using budget) within cursor
  obtain ⟨parent,mode⟩:=agree b v trace
  exact advance (packet v parent) unit (mode ▸ probe)

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem solution {σ w pr : ℕ} [NeZero pr] {P T : List (Fin σ)}
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    {Q : Program} {callback dispatch K : ℕ} {ω : Tape w} {s : Seeds σ P.length × ZMod pr}
    (gate : PublicLockHandoff P T Q callback dispatch K ω s) :
    PublicPrefixLockHandoff P T Q callback dispatch K ω s :=
  @ExactPatternStream.ImplementationProof.public_prefix_lock_handoff σ w pr _ P T hm mn twice Q callback dispatch K ω s gate
