-- Prove2me | Definitions.hex_8a.hex_11.Def_ThreeSumFull19fix4t1
-- name    : ThreeSumFull19fix4t1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T06:49:49.990061+00:00
-- url     : https://prove2.me/theorems/8a114e45-808c-5051-bd01-9d433ac1c3f9
-- title:
--   ThreeSumFull19fix4t1
-- statement:
--   ThreeSumFull19fix4t1 is a chunk in the ThreeSum development, following the published ThreeSumFull18fix4r chunk. It continues the argument, importing only that published predecessor chunk and Mathlib.

import Definitions.hex_c3.hex_66.Def_ThreeSumFull18fix4r
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightReportingFilter (from Submission/Submission/ThreeSum/LightReportingFilter.lean) -/

/-!
# Actual positive-query filtering for a reporting frontier

The scan writes exactly the indices of positive stored query counts, in input
order. Its cost is linear in the candidate count, and original input arrays
are preserved. It does not recompute or assume the query implementation.
-/

namespace ThreeSum.LightReportingFilter

open Light

variable {lim : Limits} {P : Program}

def selected (count : ℕ → ℕ) (j : ℕ) : List ℕ :=
  (List.range j).filter fun i => 0 < count i

@[simp] theorem selected_zero (count : ℕ → ℕ) : selected count 0 = [] := by
  simp [selected]

theorem selected_length_le (count : ℕ → ℕ) (j : ℕ) : (selected count j).length ≤ j := by
  exact (List.length_filter_le _ _).trans_eq List.length_range

theorem selected_succ_pos (count : ℕ → ℕ) (j : ℕ) (hj : 0 < count j) :
    selected count (j+1) = selected count j ++ [j] := by
  simp [selected,List.range_succ,List.filter_append,hj]

theorem selected_succ_zero (count : ℕ → ℕ) (j : ℕ) (hj : count j = 0) :
    selected count (j+1) = selected count j := by
  simp [selected,List.range_succ,List.filter_append,hj]

@[simp] theorem mem_selected (count : ℕ → ℕ) (j i : ℕ) :
    i ∈ selected count j ↔ i < j ∧ 0 < count i := by
  simp [selected]

theorem selected_nodup (count : ℕ → ℕ) (j : ℕ) : (selected count j).Nodup :=
  List.nodup_range.filter _

def roundBody : Stmt :=
  .ite ((Cond.lt (k 0 ) ( M ((Expr.op Op.add (v 1 ) ( v 4))))))
    ((Stmt.seq (.store ((Expr.op Op.add (v 2 ) ( v 3))) (v 4) ) ( .set 3 ((Expr.op Op.add (v 3 ) ( k 1))))))
    .skip

/-- Number of candidates, stored query counts, selected-index output. -/
def body : Stmt :=
  (Stmt.seq (
  .set 3 (k 0) ) (Stmt.seq (
  .for 4 (v 0) roundBody ) (
  .set 0 (v 3)
)))

def time (n : ℕ) : ℕ := 100*n+40

def Inv (μ : ℕ → ℤ) (count : ℕ → ℕ) (n src dst j : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ,
    σ = ⟨frame [n,src,dst,(selected count j).length,j],μ'⟩ ∧
    SegN μ' dst (selected count j) ∧ SameOutside μ μ' dst n

theorem meets {p n src dst d : ℕ} {μ : ℕ → ℤ} (count : ℕ → ℕ)
    (hp : P[p]? = some body)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : Apart src n dst n)
    (hword : ∀ i < n, (count i : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = (count i : ℤ)) :
    Meets lim P p d [n,src,dst] μ (time n)
      (fun r μ' => r = ((selected count n).length : ℤ) ∧
        SegN μ' dst (selected count n) ∧ SameOutside μ μ' dst n) := by
  have hzero : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hw
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0) (body := roundBody)
    (T := 100*n+20) (Q := Inv μ count n src dst n)
    (Inv μ count n src dst) n 80 ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨μ,?_,by simp [SegN],SameOutside.refl⟩
    simp [update_frame_setLocal]
  case round =>
    rintro j _ hj _ ⟨μ',rfl,hseg,hkeep⟩
    have hlen := selected_length_le count j
    have hreadj : μ' (src+j) = (count j : ℤ) := by
      rw [hkeep (src+j) (by omega),hread j hj]
    have hcword := hword j hj
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ) < (count j : ℤ)) (fun hpos => ?_) (fun hnot => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadj, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadj] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadj] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hposN : 0 < count j := by exact_mod_cast hpos
      have hnext := selected_succ_pos count j hposN
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+(selected count j).length) (j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((selected count j).length+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,Function.update μ' (dst+(selected count j).length) (j : ℤ),?_,?_,?_⟩
      · simp [update_frame_setLocal,hnext]
      · rw [hnext]
        exact SegN.snoc hseg j
      · exact hkeep.update ⟨by omega,by omega⟩ j
    · have hzeroN : count j = 0 := by omega
      have hnext := selected_succ_zero count j hzeroN
      with_unfolding_none refine Ends.skip ?_
      exact ⟨by simp,μ',by simp [update_frame_setLocal,hnext],hnext ▸ hseg,hkeep⟩
  case done =>
    intro σ _ hh
    exact hh
  case bound =>
    rintro j _ hj _ ⟨μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨μ',rfl,hseg,hkeep⟩
    have hlen := selected_length_le count n
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((selected count n).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hseg,hkeep⟩

def program : Program := [body]

theorem program_meets {n src dst d : ℕ} {μ : ℕ → ℤ} (count : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : Apart src n dst n)
    (hword : ∀ i < n, (count i : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = (count i : ℤ)) :
    Meets lim program 0 d [n,src,dst] μ (time n)
      (fun r μ' => r = ((selected count n).length : ℤ) ∧
        SegN μ' dst (selected count n) ∧ SameOutside μ μ' dst n) :=
  meets count rfl hw hsrc hdst hsep hword hread

end ThreeSum.LightReportingFilter
end

section
/-! unit: Submission.ThreeSum.LightReportingGather (from Submission/Submission/ThreeSum/LightReportingGather.lean) -/

/-!
# Actual indexed gathering of selected reporting masks

The index array and source array can lie on either side of the destination.
This supports reusable high-address child scratch and low-address frontier
storage without scanning discarded children or overwriting retained input.
-/

namespace ThreeSum.LightReportingGather

open Light

variable {lim : Limits} {P : Program}

def body : Stmt := pass 5 (v 3) (v 2) (M ((Expr.op Op.add (v 1 ) ( M ((Expr.op Op.add (v 0 ) ( v 5)))))))
def program : Program := [body]
def time (t : ℕ) : ℕ := 40*t+10

theorem meets {μ : ℕ → ℤ} {p indices src dst t n d : ℕ}
    (hp : P[p]? = some body) (index : ℕ → ℕ) (value : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+t ≤ lim.space) (hsrc : src+n ≤ lim.space) (hdst : dst+t ≤ lim.space)
    (hsepI : Apart indices t dst t) (hsepS : Apart src n dst t)
    (hindex : ∀ i < t, index i < n)
    (hreadI : ∀ i < t, μ (indices+i) = (index i : ℤ))
    (hreadS : ∀ i < n, μ (src+i) = value i)
    (hword : ∀ i < n, |value i| ≤ lim.word) :
    Meets lim P p d [indices,src,dst,t,n] μ (time t)
      (fun _ ν => (∀ i < t, ν (dst+i) = value (index i)) ∧ SameOutside μ ν dst t) := by
  refine .of_body hp (Ends.pass (fun i => value (index i))
    (fun i hi => ?_) ⟨fun i hi => wrote_done (f := fun i => value (index i)) hi,by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
    hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  have hidx := hindex i hi
  have hreadIdx : wrote μ dst (fun i => value (index i)) i (indices+i) = (index i : ℤ) :=
    (wrote_rest (by rcases hsepI with h | h <;> omega)).trans (hreadI i hi)
  have hreadVal : wrote μ dst (fun i => value (index i)) i (src+index i) = value (index i) :=
    (wrote_rest (by rcases hsepS with h | h <;> omega)).trans (hreadS _ hidx)
  have hv := abs_le.mp (hword _ hidx)
  ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadIdx, hreadVal] <;> omega)

theorem program_meets {μ : ℕ → ℤ} {indices src dst t n d : ℕ}
    (index : ℕ → ℕ) (value : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+t ≤ lim.space) (hsrc : src+n ≤ lim.space) (hdst : dst+t ≤ lim.space)
    (hsepI : Apart indices t dst t) (hsepS : Apart src n dst t)
    (hindex : ∀ i < t, index i < n)
    (hreadI : ∀ i < t, μ (indices+i) = (index i : ℤ))
    (hreadS : ∀ i < n, μ (src+i) = value i)
    (hword : ∀ i < n, |value i| ≤ lim.word) :
    Meets lim program 0 d [indices,src,dst,t,n] μ (time t)
      (fun _ ν => Seg ν dst (List.ofFn fun i : Fin t => value (index i.val)) ∧
        SameOutside μ ν dst t) := by
  apply (meets rfl index value hw hindices hsrc hdst hsepI hsepS hindex hreadI hreadS hword).mono le_rfl
  rintro r ν ⟨hout,hkeep⟩
  refine ⟨?_,hkeep⟩
  intro i hi
  have hi' : i < t := by simpa only [List.length_ofFn] using hi
  simpa only [List.getElem_ofFn] using hout i hi'

end ThreeSum.LightReportingGather
end

section
/-! unit: Submission.ThreeSum.LightReportingGatherPair (from Submission/Submission/ThreeSum/LightReportingGatherPair.lean) -/

/-! # Actual aligned gathering of both selected reporting-prefix mask arrays -/

namespace ThreeSum.LightReportingGatherPair

open Light

variable {lim : Limits}

def body (pGather : ℕ) : Stmt :=
  (Stmt.seq (
  .call pGather [v 0,v 1,v 5,v 3,v 4] 7 ) (
  .call pGather [v 0,v 2,v 6,v 3,v 4] 0
))

def program : Program := LightReportingGather.program ++ [body 0]
def time (t : ℕ) : ℕ := 2*LightReportingGather.time t+60

theorem program_meets {μ : ℕ → ℤ} {indices srcL srcR dstL dstR t n d : ℕ}
    (index : ℕ → ℕ) (left right : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+t ≤ lim.space) (hsrcL : srcL+n ≤ lim.space) (hsrcR : srcR+n ≤ lim.space)
    (hdstL : dstL+t ≤ lim.space) (hdstR : dstR+t ≤ lim.space)
    (hsepIL : Apart indices t dstL t) (hsepIR : Apart indices t dstR t)
    (hsepLL : Apart srcL n dstL t) (hsepRL : Apart srcR n dstL t)
    (hsepRR : Apart srcR n dstR t) (hsepOut : Apart dstL t dstR t)
    (hindex : ∀ i < t, index i < n)
    (hreadI : ∀ i < t, μ (indices+i) = (index i : ℤ))
    (hreadL : ∀ i < n, μ (srcL+i) = left i) (hreadR : ∀ i < n, μ (srcR+i) = right i)
    (hwordL : ∀ i < n, |left i| ≤ lim.word) (hwordR : ∀ i < n, |right i| ≤ lim.word)
    (hd : d < lim.depth) :
    Meets lim program 1 d [indices,srcL,srcR,t,n,dstL,dstR] μ (time t)
      (fun _ ν => Seg ν dstL (List.ofFn fun i : Fin t => left (index i.val)) ∧
        Seg ν dstR (List.ofFn fun i : Fin t => right (index i.val)) ∧
        SameOutside2 μ ν dstL t dstR t) := by
  apply Meets.of_body (p := 1) (by rfl : program[1]? = some (body 0))
  unfold body time
  have hl := (LightReportingGather.program_meets (d := d+1) (μ := μ)
    index left hw hindices hsrcL hdstL hsepIL hsepLL hindex hreadI hreadL hwordL).append [body 0]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingGather.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingGather.time] <;> omega)
      on_goal -1 => (rintro ret μ₁ ⟨hleft,hkeepL⟩; try with_unfolding_none refine Ends.skip ?_))
  have hiRead (i : ℕ) (hi : i < t) : μ₁ (indices+i) = (index i : ℤ) :=
    (hkeepL _ (by rcases hsepIL with h | h <;> omega)).trans (hreadI i hi)
  have hrRead (i : ℕ) (hi : i < n) : μ₁ (srcR+i) = right i :=
    (hkeepL _ (by rcases hsepRL with h | h <;> omega)).trans (hreadR i hi)
  have hr := (LightReportingGather.program_meets (d := d+1) (μ := μ₁)
    index right hw hindices hsrcR hdstR hsepIR hsepRR hindex hiRead hrRead hwordR).append [body 0]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingGather.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingGather.time] <;> omega)
      on_goal -1 => (rintro ret₂ μ₂ ⟨hright,hkeepR⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hleft.of_sameOutside hkeepR (by simpa only [List.length_ofFn] using hsepOut),hright,?_⟩
  intro i hi
  exact (hkeepR i hi.2).trans (hkeepL i hi.1)

theorem time_bound (t : ℕ) : time t ≤ 80*t+80 := by
  unfold time LightReportingGather.time
  omega

end ThreeSum.LightReportingGatherPair
end

section
/-! unit: Submission.ThreeSum.ReportingHostSuffixValueBounds (from Submission/Submission/ThreeSum/ReportingHostSuffixValueBounds.lean) -/

/-! # Original prefix counts fit the shrinking-suffix query word bound -/

namespace ThreeSum.ReportingHostSuffixValueBounds

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix
open scoped BigOperators

theorem abs_value_le_card {W cut stage B D : ℕ} (f g : Finset (Fin W) → ℤ)
    (preL preR Q : Finset (Fin W)) (hstage : stage ≤ W)
    (hL : (preL ∪ Q).card ≤ cut) (hR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ B)
    (hg : ∀ S, S.card ≤ cut → |g S| ≤ D) :
    |ReportingHostQueryBounds.value f g stage preL preR Q| ≤
      ((2^Q.card*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by
  unfold ReportingHostQueryBounds.value
  rw [SignedLeaf.mobius_eq_signed_sum,abs_mul,abs_neg_one_pow,one_mul]
  calc
    _ ≤ ∑ S ∈ Q.powerset, |SignedLeaf.value f g stage preL preR S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ Q.powerset, (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro S hS
      have hs := Finset.mem_powerset.mp hS
      exact SignedLeaf.abs_value_le f g stage preL preR S hstage
        ((Finset.card_le_card (Finset.union_subset_union (le_refl preL) hs)).trans hL)
        ((Finset.card_le_card (Finset.union_subset_union (le_refl preR) hs)).trans hR) hf hg
    _ = _ := by simp [Nat.cast_mul]

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem prefix_count_le_word {h J k t : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hvalueWord : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) k) (suffixStage J (512*h) k)
      (residualSize h J k) t B.card C.card : ℤ) ≤ lim.word) :
    (prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℤ) ≤ lim.word := by
  have hQ : ∀ i, (outputRows w.2.2 i).card = 2*h :=
    fun i => LayerCounts.mem_vertices.mp (w.2.2 i).2.property
  have hprefix : ∀ j ∈ prefixIndices J k,
      prefixRows (J := J) pre j ⊆ outputRows w.2.2 j ∧ (prefixRows (J := J) pre j).card = h := by
    intro j hj
    exact hp.2 j (mem_prefixIndices.mp hj)
  have hQc : (querySet k (outputRows w.2.2)).card = residualSize h J k := querySet_card hk _ hQ
  have hv := abs_value_le_card
    (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
    (leftPrefix k (prefixRows (J := J) pre))
    (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre))
    (querySet k (outputRows w.2.2)) (suffixStage_le J (512*h) k)
    (left_union_card_le hk _ _ hQ (fun j hj => (hprefix j hj).2))
    (right_union_card_le hk _ _ hQ hprefix)
    (fun S _ => leftSource_abs_le pMod B b w.2.2 S)
    (fun S _ => rightSource_abs_le pMod shift C c w.2.2 S)
  change |queryValue pMod shift B C b c w.2.2 k (prefixRows (J := J) pre)| ≤ _ at hv
  rw [queryValue_eq_prefixQuery pMod shift A B C a b c w pre hk hp hkey,Int.abs_natCast,hQc] at hv
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
    (LightReportingSuffixBoxes.residual_le_suffix (h := h) (J := J) (k := k))
  have hmul := Nat.mul_le_mul_right
    ((2^(suffixStage J (512*h) k)*B.card)*(2^(suffixStage J (512*h) k)*C.card)) hpow
  have hm : 2^(suffixStage J (512*h) k)*
      ((2^(suffixStage J (512*h) k)*B.card)*(2^(suffixStage J (512*h) k)*C.card)) ≤
      LightSparseQuery.magnitudeBound (suffixStage J (512*h) k) (suffixStage J (512*h) k)
        (residualSize h J k) t B.card C.card := Nat.le_mul_of_pos_left _ (by omega)
  exact hv.trans ((Int.ofNat_le.mpr (hmul.trans hm)).trans hvalueWord)

end ThreeSum.ReportingHostSuffixValueBounds
end

section
/-! unit: Submission.ThreeSum.LightReportingCatalogBatch (from Submission/Submission/ThreeSum/LightReportingCatalogBatch.lean) -/

/-!
# Actual raw-count batching through the physical suffix-box catalog

Each candidate supplies only its two constructed prefix masks. A real sorted
lookup chooses its cached suffix box, and the actual sparse query stores the
original raw prefix count. The catalog is shared and preserved by all calls.
-/

namespace ThreeSum.LightReportingCatalogBatch

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog

set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def roundBody (pQuery : ℕ) : Stmt :=
  (Stmt.seq (
  .set 23 (M ((Expr.op Op.add (v 16 ) ( v 22)))) ) (Stmt.seq (
  .set 24 (M ((Expr.op Op.add (v 17 ) ( v 22)))) ) (Stmt.seq (
  .call pQuery [v 0,v 1,v 2,v 3,v 23,v 4,v 24,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 20,v 21] 25 ) (
  .store ((Expr.op Op.add (v 19 ) ( v 22))) (v 25)
))))

def body (pQuery : ℕ) : Stmt := .for 22 (v 18) (roundBody pQuery)

def program : Program := LightReportingCatalogQuery.program ++ [body 35]

def time (h J k t n : ℕ) : ℕ := n*(LightReportingCatalogQuery.time h J k t+180)+30

def Inv (μ : ℕ → ℤ) (counts : ℕ → ℕ)
    (h J k t Qmask baseL baseR boxCut indexBase ptrBase inL inR n dst maskBase work j : ℕ)
    (σ : State) : Prop :=
  ∃ (a b r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,k*h,
      suffixStage J (512*h) k,k*(512*h),residualSize h J k,Qmask,t,baseL,baseR,
      boxCut,indexBase,ptrBase,count h k,inL,inR,n,dst,maskBase,work,j,a,b,r],μ'⟩ ∧
    (∀ i < j, μ' (dst+i) = (counts i : ℤ)) ∧ KeptBut μ μ' maskBase dst n

theorem program_meets
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase indexBase ptrBase inL inR n dst maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pres : ℕ → List (Finset (Fin (512*h)))) (hk : k ≤ J)
    (hp : ∀ i < n, ValidPrefix w.2.2 k (pres i))
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ dst)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ dst)
    (hindex : indexBase+count h k ≤ dst) (hptr : ptrBase+count h k ≤ dst)
    (hboxesEnd : boxBase+count h k*stride (suffixStage J (512*h) k) boxCut ≤ dst)
    (hinL : inL+n ≤ dst) (hinR : inR+n ≤ dst) (hdst : dst+n ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems (residualSize h J k) t ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hpowSpace : work+(2*width h J+2) ≤ lim.space)
    (hemodSpace : work+(Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h k)+1)+2) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hlookupWord : (LightReportingCatalogLookup.word (width h J) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) k) (suffixStage J (512*h) k)
      (residualSize h J k) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J k+1) (hboxCut : boxCut ≤ residualSize h J k)
    (hflags : residualSize h J k-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hindexData : ∃ S : List ℤ, Seg μ indexBase S ∧
      S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
      S.Pairwise (· ≤ ·))
    (hptrs : SegN μ ptrBase (List.ofFn fun i : Fin (count h k) =>
      boxBase+i.val*stride (suffixStage J (512*h) k) boxCut))
    (hboxes : ∀ i < count h k, LightBoxStages.StoredThrough μ
      (boxBase+i*stride (suffixStage J (512*h) k) boxCut) boxCut
      (leafWeight (block_fit hk) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
        (suffixStage J (512*h) k) (preL h J k i) (preR h J k i))
      (suffixStage J (512*h) k))
    (hreadL : ∀ i < n, μ (inL+i) = (subsetMask (leftPrefix k (prefixRows (J := J) (pres i))) : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) =
      (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (pres i))) : ℤ))
    (hd : depth+2*width h J+13 ≤ lim.depth) :
    Meets lim program 36 depth
      [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,k*h,
        suffixStage J (512*h) k,k*(512*h),residualSize h J k,subsetMask (querySet k (outputRows w.2.2)),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h k,inL,inR,n,dst,maskBase,work]
      μ (time h J k t n)
      (fun _ μ' => SegN μ' dst (List.ofFn fun i : Fin n =>
          prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k (pres i.val)) ∧
        KeptBut μ μ' maskBase dst n) := by
  let counts := fun i => prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k (pres i)
  obtain ⟨S,hseg,hperm,hsorted⟩ := hindexData
  have hlen : S.length = count h k := hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
  have hmask (U : Finset (Fin (width h J))) : (subsetMask U : ℤ) ≤ lim.word := by
    have hpow : (2^(width h J) : ℕ) ≤ (width h J+1)*2^(width h J+1) :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (Int.ofNat_le.mpr ((subsetMask_isMask U).1.le.trans hpow)).trans hword
  apply Meets.of_body (p := 36) (by rfl : program[36]? = some (body 35))
  unfold body time
  refine Ends.for (lim := lim) (P := program) (d := depth) (i := 22) (hi := v 18) (body := roundBody 35)
    (Inv μ counts h J k t (subsetMask (querySet k (outputRows w.2.2)))
      baseL baseR boxCut indexBase ptrBase inL inR n dst maskBase work)
    n (LightReportingCatalogQuery.time h J k t+150) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,μ,?_,by simp,SameOn.refl⟩
    simp [update_frame_setLocal]
    change frame ([(width h J : ℤ),sourceCut h J,suffixStage J (512*h) k,k*h,k*h,
      suffixStage J (512*h) k,k*(512*h),residualSize h J k,subsetMask (querySet k (outputRows w.2.2)),
      t,baseL,baseR,boxCut,indexBase,ptrBase,count h k,inL,inR,n,dst,maskBase,work,0]) =
      frame ([(width h J : ℤ),sourceCut h J,suffixStage J (512*h) k,k*h,k*h,
        suffixStage J (512*h) k,k*(512*h),residualSize h J k,subsetMask (querySet k (outputRows w.2.2)),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h k,inL,inR,n,dst,maskBase,work,0] ++ [0,0,0])
    exact (frame_append_zeros _ 3).symm
  case round =>
    rintro j _ hj _ ⟨left,right,result,μ',rfl,hout,hkeep⟩
    have hkread (z : ℕ) (hz : z < dst) : μ' z = μ z := hkeep z ⟨by omega,Or.inl hz⟩
    have hlread := (hkread (inL+j) (by omega)).trans (hreadL j hj)
    have hrread := (hkread (inR+j) (by omega)).trans (hreadR j hj)
    have hlword := hmask (leftPrefix k (prefixRows (J := J) (pres j)))
    have hrword := hmask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (pres j)))
    have hsourceL := LightSignedLeafBatch.storedThrough_of_on hstoredL
      (by intro z _ hz; exact hkread z (hz.trans_le hdataL))
    have hsourceR := LightSignedLeafBatch.storedThrough_of_on hstoredR
      (by intro z _ hz; exact hkread z (hz.trans_le hdataR))
    have hindexData' : ∃ S : List ℤ, Seg μ' indexBase S ∧
        S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
        S.Pairwise (· ≤ ·) := by
      refine ⟨S,?_,hperm,hsorted⟩
      intro z hz
      exact (hkread _ (by rw [hlen] at hz; omega)).trans (hseg z hz)
    have hptrs' : SegN μ' ptrBase (List.ofFn fun i : Fin (count h k) =>
        boxBase+i.val*stride (suffixStage J (512*h) k) boxCut) := by
      intro z hz
      have hz' : z < count h k := by simpa only [List.length_map,List.length_ofFn] using hz
      exact (hkread _ (by omega)).trans (hptrs z hz)
    have hboxes' (z : ℕ) (hz : z < count h k) :=
      ReportingHostQueryBounds.boxStored_of_on (hboxes z hz) (by
        intro u _ hu
        exact hkread u (hu.trans_le (ReportingHostCatalogSelection.selected_box_end hz hboxesEnd)))
    have hv := ReportingHostSuffixValueBounds.prefix_count_le_word pMod shift A B C a b c w (pres j)
      hk (hp j hj) hkey hvalueWord
    change (counts j : ℤ) ≤ lim.word at hv
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (leftPrefix k (prefixRows (J := J) (pres j))) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlread, LightReportingCatalogQuery.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlread, LightReportingCatalogQuery.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlread, LightReportingCatalogQuery.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (pres j))) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrread, LightReportingCatalogQuery.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrread, LightReportingCatalogQuery.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrread, LightReportingCatalogQuery.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hquery := (LightReportingCatalogQuery.program_meets (depth := depth+1) (μ := μ')
      pMod shift A B C a b c w (pres j) hk (hp j hj) hkey hw
      (by omega) (by omega) (by omega) (by omega) (by omega) hmasks hspace hpowSpace hemodSpace
      hword hlookupWord hvalueWord ht hboxCut hflags hsourceL hsourceR hindexData' hptrs' hboxes'
      (by omega)).append [body 35]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hquery _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hquery ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingCatalogQuery.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingCatalogQuery.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingCatalogQuery.time] <;> omega)
      on_goal -1 => (rintro value ν ⟨hvalue,hkeepQ⟩; try with_unfolding_none refine Ends.skip ?_))
    change value = (counts j : ℤ) at hvalue
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+j) (counts j : ℤ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hvalue, LightReportingCatalogQuery.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hvalue, LightReportingCatalogQuery.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hvalue, LightReportingCatalogQuery.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(subsetMask (leftPrefix k (prefixRows (J := J) (pres j))) : ℤ),
      (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (pres j))) : ℤ),value,
      Function.update ν (dst+j) (counts j : ℤ),?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro z hz
      by_cases he : z = j
      · subst z; simp
      · have hzj : z < j := by omega
        rw [Function.update_of_ne (by omega),hkeepQ (dst+z) ⟨by omega,Or.inl (by omega)⟩]
        exact hout z hzj
    · intro z hz
      rw [Function.update_of_ne (by rcases hz.2 with h | h <;> omega)]
      exact (hkeepQ z ⟨by omega,Or.inl hz.1⟩).trans (hkeep z hz)
  case done =>
    rintro _ _ ⟨left,right,result,μ',rfl,hout,hkeep⟩
    refine ⟨?_,hkeep⟩
    intro j hj
    have hj' : j < n := by simpa only [List.length_map,List.length_ofFn] using hj
    have hh := hout j hj'
    simpa only [List.getElem_map,List.getElem_ofFn] using hh
  case bound =>
    rintro j _ hj _ ⟨left,right,result,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

theorem time_bound {h J k t n : ℕ} (hk : k ≤ J) (ht : t ≤ residualSize h J k+1) :
    time h J k t n ≤
      21000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1)*(n+1) := by
  have hq := LightReportingCatalogQuery.time_bound hk ht
  have hp : 1 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold time
  nlinarith [Nat.mul_le_mul_left n hq]

end ThreeSum.LightReportingCatalogBatch
end


