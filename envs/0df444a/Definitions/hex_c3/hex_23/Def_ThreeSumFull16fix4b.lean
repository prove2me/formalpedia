-- Prove2me | Definitions.hex_c3.hex_23.Def_ThreeSumFull16fix4b
-- name    : ThreeSumFull16fix4b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:58:24.655118+00:00
-- url     : https://prove2.me/theorems/c3237c3a-dcf3-5871-887e-e572f599dca8
-- title:
--   ThreeSumFull16fix4b
-- statement:
--   ThreeSumFull16fix4b is the next chunk in the ThreeSum development, following the published 16fix4a chunk. It continues the argument, importing only the published 16fix4a predecessor.

import Definitions.hex_06.hex_fb.Def_ThreeSumFull16fix4a

import Mathlib
import Mathlib.Data.Nat.Choose.Vandermonde

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightSourceBandStep (from Submission/Submission/ThreeSum/LightSourceBandStep.lean) -/

/-! # One actual original-band histogram, buckets, and six pointer headers -/

namespace ThreeSum.LightSourceBandStep

open Light BandPartition SourceBandLayout

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def tailBody (pOriginal : ℕ) : Stmt :=
  (Stmt.seq (
  .set 15 ((Expr.op Op.sub (v 14 ) ( v 13))) ) (Stmt.seq (
  .set 16 ((Expr.op Op.add (v 9 ) ( (Expr.op Op.mul (v 12 ) ( v 10))))) ) (Stmt.seq (
  .set 17 ((Expr.op Op.add (v 16 ) ( v 4))) ) (Stmt.seq (
  .set 18 ((Expr.op Op.add (v 17 ) ( v 7))) ) (Stmt.seq (
  .set 19 ((Expr.op Op.add (Expr.op Op.add (v 18 ) ( v 4 )) ( k 1))) ) (Stmt.seq (
  .set 20 ((Expr.op Op.add (v 19 ) ( v 4))) ) (Stmt.seq (
  .call pOriginal [(Expr.op Op.add (v 0 ) ( v 13)),v 15,v 3,v 4,v 5,v 16,v 17,v 18,v 19,v 20,v 11] 21 ) (Stmt.seq (
  .store ((Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 6 ) ( v 12))))) (v 13) ) (Stmt.seq (
  .store ((Expr.op Op.add (Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 6 ) ( v 12)) )) ( k 1))) (v 15) ) (Stmt.seq (
  .store ((Expr.op Op.add (Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 6 ) ( v 12)) )) ( k 2))) (v 17) ) (Stmt.seq (
  .store ((Expr.op Op.add (Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 6 ) ( v 12)) )) ( k 3))) (v 16) ) (Stmt.seq (
  .store ((Expr.op Op.add (Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 6 ) ( v 12)) )) ( k 4))) (v 18) ) (
  .store ((Expr.op Op.add (Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 6 ) ( v 12)) )) ( k 5))) (v 20)
)))))))))))))

def body (pOriginal : ℕ) : Stmt :=
  (Stmt.seq (
  .set 13 ((Expr.op Op.mul (v 12 ) ( v 2))) ) (Stmt.seq (
  .set 14 ((Expr.op Op.mul (((Expr.op Op.add (v 12 ) ( k 1))) ) ( v 2))) ) (Stmt.seq (
  .ite ((Cond.lt (v 1 ) ( v 14))) (.set 14 (v 1)) .skip ) (
  tailBody pOriginal
))))

def charge (n g p m U D : ℕ) : ℕ :=
  498*cap n g*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+233*m+333

def tailTime (n g p m U D : ℕ) : ℕ := charge n g p m U D+1000
def time (n g p m U D : ℕ) : ℕ := charge n g p m U D+1200

def word (n g p m U D : ℕ) : ℕ := LightSourceResidues.word p m U D+n+g+2

structure Procs (P : Program) (pMain : ℕ) where
  pOriginal : ℕ
  original : LightSourceBucketOriginal.Procs P pOriginal
  main : P[pMain]? = some (body pOriginal)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem original_time_le (n g p m U D i : ℕ) :
    LightSourceBucketOriginal.time (len n g i) p m U D ≤ charge n g p m U D := by
  have ht := LightSourceBucketOriginal.time_bound (len n g i) p m U D
  apply ht.trans
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 498 (len_le_cap n g i))) (233*m)) 333

theorem tail_ends {pOriginal : ℕ} (C : LightSourceBucketOriginal.Procs P pOriginal)
    {μ : ℕ → ℤ} {src n g p m base U D i last : ℕ} {shift : ℤ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+3 < lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 < m) (hi : i < size n g)
    (hsrc : src+n ≤ base) (hlast : last=stop n g i)
    (hspace : LightSourceResidues.space (work base n g m) p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word n g p m U D : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (src+j)=f j) (hvalues : ∀ j < n, |f j| ≤ (U : ℤ)) :
    Ends lim P d (tailBody pOriginal)
      ⟨frame [src,n,g,p,m,shift,base,cap n g,size n g,data base n g,stride n g m,
        work base n g m,i,start g i,last],μ⟩
      (tailTime n g p m U D) (fun σ =>
        SourceBandData.At σ.mem f base n g p m shift i ∧
        KeptBut μ σ.mem (hist base n g m i) (base+6*i) 6) := by
  subst last
  have hwork : work base n g m ≤ lim.space := by
    unfold LightSourceResidues.space at hspace
    omega
  have hcap := len_le_cap n g i
  have hflat := flat_end_le_work (base := base) (m := m) hi
  have hhead := header_end (base := base) (m := m) hi
  have hdata := data_le_hist base n g m i
  have hhist : hist base n g m i ≤ work base n g m := by
    unfold flat cursor offsets codes at hflat
    omega
  have hb : base ≤ hist base n g m i := by unfold data at hdata; omega
  have hstop := stop_le n g i
  have hstart := start_lt_stop hg hi
  have hlen := start_add_len hg hi
  have hprod : (i : ℤ)*(stride n g m : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show i*stride n g m ≤ lim.space by unfold hist at hhist; omega) :
      (i : ℤ)*(stride n g m : ℤ) ≤ lim.space).trans hw
  have hprodN : (0 : ℤ) ≤ (i : ℤ)*(stride n g m : ℤ) := by positivity
  have hheadprod : (6 : ℤ)*(i : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show 6*i ≤ lim.space by omega) : (6 : ℤ)*(i : ℤ) ≤ lim.space).trans hw
  have hcodes : codes base n g m i ≤ work base n g m := by
    unfold flat cursor offsets at hflat
    omega
  have hoffsets : offsets base n g m i ≤ work base n g m := by
    unfold flat cursor at hflat
    omega
  have hcursor : cursor base n g m i ≤ work base n g m := by unfold flat at hflat; omega
  have hhistAddr : (data base n g : ℤ)+(i : ℤ)*(stride n g m : ℤ) ≤ lim.word :=
    (by exact_mod_cast (hhist.trans hwork) :
      (data base n g : ℤ)+(i : ℤ)*(stride n g m : ℤ) ≤ lim.space).trans hw
  have hcodesAddr : hist base n g m i+m ≤ lim.space := hcodes.trans hwork
  have hoffsetsAddr : codes base n g m i+cap n g ≤ lim.space := hoffsets.trans hwork
  have hcursorAddr : offsets base n g m i+m+1 ≤ lim.space := hcursor.trans hwork
  have hflatAddr : cursor base n g m i+m ≤ lim.space := by unfold flat at hflat; omega
  have hword' : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show LightSourceResidues.word p m U D ≤ word n g p m U D by
      unfold word; omega)).trans hword
  unfold tailBody tailTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (len n g i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, len, ]; first | omega | (ring_nf; omega)) | omega | (simp [len] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, len] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (hist base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hist, ]; first | omega | (ring_nf; omega)) | omega | (simp [hist] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hist] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (codes base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, codes, ]; first | omega | (ring_nf; omega)) | omega | (simp [codes] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, codes] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (offsets base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, offsets, ]; first | omega | (ring_nf; omega)) | omega | (simp [offsets] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, offsets] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (cursor base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cursor, ]; first | omega | (ring_nf; omega)) | omega | (simp [cursor] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cursor] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (flat base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flat, ]; first | omega | (ring_nf; omega)) | omega | (simp [flat] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, flat] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have horiginal := C.meets (d := d+1) (μ := μ) (src := src+start g i) (N := len n g i)
    (p := p) (m := m) (shift := shift) (hist := hist base n g m i) (codes := codes base n g m i)
    (offsets := offsets base n g m i) (cursor := cursor base n g m i) (flat := flat base n g m i)
    (work := work base n g m) (U := U) (D := D) hw (by omega) hp hm (by omega)
    le_rfl (by unfold offsets; omega) le_rfl le_rfl (by omega) hspace hshift hword'
    (by
      intro j hj
      have hj' := input_index hg hi hj
      rw [Nat.add_assoc,hread _ hj']
      exact hvalues _ hj')
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((horiginal.mono_time (original_time_le n g p m U D i)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (horiginal.mono_time (original_time_le n g p m U D i)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro r ν ⟨buckets,counts,keys,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+6*i) (start g i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+6*i+1) (len n g i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+6*i+2) (codes base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+6*i+3) (hist base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+6*i+4) (offsets base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+6*i+5) (flat base n g m i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  dsimp only
  have hkey : ∀ j < len n g i,
      LightSourceResidues.key p m shift (μ (src+start g i+j))=key f g p m shift i j := by
    intro j hj
    rw [Nat.add_assoc,hread _ (input_index hg hi hj)]
    rfl
  have stored := buckets_congr buckets hkey
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩⟩,?_⟩
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_self]
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_self]
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
  · rw [Function.update_of_ne (by omega),Function.update_self]
  · exact Function.update_self ..
  · intro j hj
    have ha : base+6*i+6 ≤ codes base n g m i+j := by unfold codes; omega
    repeat' rw [Function.update_of_ne (by omega)]
    exact (keys j hj).trans (congrArg Int.ofNat (hkey j hj))
  · intro q hq
    repeat' rw [Function.update_of_ne (by omega)]
    exact (counts q hq).trans (congrArg Int.ofNat (count_congr hkey le_rfl q))
  · intro q hq
    have ha : base+6*i+6 ≤ offsets base n g m i+q := by unfold offsets codes; omega
    repeat' rw [Function.update_of_ne (by omega)]
    exact stored.offsets q hq
  · intro j hj
    have ha : base+6*i+6 ≤ flat base n g m i+SourceBuckets.position (key f g p m shift i) (len n g i) j := by
      unfold flat cursor offsets codes
      omega
    repeat' rw [Function.update_of_ne (by omega)]
    exact stored.indices j hj
  · intro x hx
    repeat' rw [Function.update_of_ne (by omega)]
    exact kept x hx.1

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {src n g p m base U D i : ℕ} {shift : ℤ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+3 < lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 < m) (hi : i < size n g)
    (hsrc : src+n ≤ base)
    (hspace : LightSourceResidues.space (work base n g m) p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word n g p m U D : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (src+j)=f j) (hvalues : ∀ j < n, |f j| ≤ (U : ℤ)) :
    Meets lim P pMain d
      [src,n,g,p,m,shift,base,cap n g,size n g,data base n g,stride n g m,work base n g m,i]
      μ (time n g p m U D) (fun _ ν =>
        SourceBandData.At ν f base n g p m shift i ∧
        KeptBut μ ν (hist base n g m i) (base+6*i) 6) := by
  have hidx : i*g < n := start_lt hg hi
  have hcount := size_le n g
  have hnext : (i+1)*g ≤ n+g := by nlinarith
  have hwordN : ((n+g+2 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show n+g+2 ≤ word n g p m U D by unfold word; omega)).trans hword
  have hprod : (i : ℤ)*(g : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show i*g ≤ n+g+2 by omega) :
      (i : ℤ)*(g : ℤ) ≤ ((n+g+2 : ℕ) : ℤ)).trans hwordN
  have hprodN : (0 : ℤ) ≤ (i : ℤ)*(g : ℤ) := by positivity
  have hnextZ : ((i : ℤ)+1)*(g : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show (i+1)*g ≤ n+g+2 by omega) :
      ((i : ℤ)+1)*(g : ℤ) ≤ ((n+g+2 : ℕ) : ℤ)).trans hwordN
  have hnextN : (0 : ℤ) ≤ ((i : ℤ)+1)*(g : ℤ) := by positivity
  have htailTime : tailTime n g p m U D=charge n g p m U D+1000 := rfl
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (start g i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, start, tailTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [start, tailTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, start, tailTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((i+1)*g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tailTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [tailTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, tailTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((n : ℤ) < (((i+1)*g : ℕ) : ℤ)) (fun hlarge => ?_) (fun hlarge => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tailTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [tailTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, tailTime] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hmin : n=stop n g i := by unfold stop; omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tailTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [tailTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, tailTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus (refine Ends.pieceLast (tail_ends C.original (last := n) f hw hd hg hp hm hi hsrc hmin hspace hshift hword hread hvalues) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hmin : (i+1)*g=stop n g i := by unfold stop; omega
    (focus (refine Ends.pieceLast (tail_ends C.original (last := (i+1)*g) f hw hd hg hp hm hi hsrc hmin hspace hshift hword hread hvalues) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

end ThreeSum.LightSourceBandStep
end

section
/-! unit: Submission.ThreeSum.LightSourceBandBatch (from Submission/Submission/ThreeSum/LightSourceBandBatch.lean) -/

/-! # Actual once-per-original-band histogram and bucket loop -/

namespace ThreeSum.LightSourceBandBatch

open Light BandPartition SourceBandLayout

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def body (pStep : ℕ) : Stmt :=
  .for 12 (v 8) (
    .call pStep [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 13)

def time (n g p m U D : ℕ) : ℕ :=
  size n g*(LightSourceBandStep.time n g p m U D+180)+20

structure Procs (P : Program) (pMain : ℕ) where
  pStep : ℕ
  step : LightSourceBandStep.Procs P pStep
  main : P[pMain]? = some (body pStep)

def Inv (μ : ℕ → ℤ) (f : ℕ → ℤ) (src n g p m base : ℕ) (shift : ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [src,n,g,p,m,shift,base,cap n g,size n g,data base n g,stride n g m,
      work base n g m,i,r],ν⟩ ∧
    (∀ j < i, SourceBandData.At ν f base n g p m shift j) ∧ Kept μ ν base

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {src n g p m base U D : ℕ} {shift : ℤ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+4 < lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ base)
    (hspace : LightSourceResidues.space (work base n g m) p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (LightSourceBandStep.word n g p m U D : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (src+j)=f j) (hvalues : ∀ j < n, |f j| ≤ (U : ℤ)) :
    Meets lim P pMain d
      [src,n,g,p,m,shift,base,cap n g,size n g,data base n g,stride n g m,work base n g m]
      μ (time n g p m U D) (fun _ ν =>
        (∀ i < size n g, SourceBandData.At ν f base n g p m shift i) ∧ Kept μ ν base) := by
  have hwork : work base n g m ≤ lim.space := by unfold LightSourceResidues.space at hspace; omega
  have hbase : base ≤ work base n g m := by
    have hh := data_le_hist base n g m (size n g)
    unfold data at hh
    exact (by omega : base ≤ hist base n g m (size n g))
  have hcount := size_le n g
  apply Meets.of_body C.main
  unfold body time
  refine Ends.for (Inv μ f src n g p m base shift) (size n g)
    (LightSourceBandStep.time n g p m U D+172) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro i hi; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hread' : ∀ j < n, ν (src+j)=f j := by
      intro j hj
      exact (kept _ (by omega)).trans (hread j hj)
    have hrun := C.step.meets (d := d+1) (μ := ν) (src := src) (n := n) (g := g)
      (p := p) (m := m) (base := base) (U := U) (D := D) (shift := shift) (i := i)
      f hw (by omega) hg hp hm hi hsrc hspace hshift hword hread' hvalues
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro s ν' ⟨stored,kept'⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,s,ν',by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (written j hj).of_later kept' hm hj hi
      · exact stored
    · intro x hx
      have hb := data_le_hist base n g m i
      unfold data at hb
      exact (kept' x ⟨by omega,Or.inl (by omega)⟩).trans (kept x hx)
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    simp

theorem time_bound (n g p m U D : ℕ) (hg : 0 < g) :
    time n g p m U D ≤
      996*n*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+size n g*(233*m+1713)+20 := by
  have hc := capacity_product_le n g hg
  have hh := Nat.mul_le_mul_left 498 (Nat.mul_le_mul_right
    (Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1) hc)
  unfold time LightSourceBandStep.time LightSourceBandStep.charge
  nlinarith

end ThreeSum.LightSourceBandBatch
end

section
/-! unit: Submission.ThreeSum.LightSourceBandSetup (from Submission/Submission/ThreeSum/LightSourceBandSetup.lean) -/

/-!
# Original source array to a complete packed band catalog

The band count, truncated capacity, all pointer-table addresses, and shared
remainder scratch are computed by actual RAM expressions. Each original
slice is visited once by the existing code/histogram/prefix/scatter program.
-/

namespace ThreeSum.LightSourceBandSetup

open Light BandPartition SourceBandLayout

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def addressBody (pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (k 6 ) ( v 8))))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (Expr.op Op.add ((Expr.op Op.mul (k 3 ) ( v 4)) ) ( k 1 )) ( (Expr.op Op.mul (k 2 ) ( v 7))))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (v 9 ) ( (Expr.op Op.mul (v 8 ) ( v 10))))) ) (Stmt.seq (
  .call pBatch [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 12 ) (
  .set 0 (v 11)
)))))

def countBody (pDivide pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .set 8 (k 0) ) (Stmt.seq (
  .ite ((Cond.lt (k 0 ) ( v 1)))
    ((Stmt.seq (.call pDivide [(Expr.op Op.sub (v 1 ) ( k 1)),v 2] 8 ) (
      .set 8 ((Expr.op Op.add (v 8 ) ( k 1)))))) .skip ) (
  addressBody pBatch
)))

def body (pDivide pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .set 7 (v 2) ) (Stmt.seq (
  .ite ((Cond.lt (v 1 ) ( v 2))) (.set 7 (v 1)) .skip ) (
  countBody pDivide pBatch
)))

def addressTime (n g p m U D : ℕ) : ℕ := LightSourceBandBatch.time n g p m U D+250
def countTime (n g p m U D : ℕ) : ℕ :=
  LightSmallDivide.time (n-1) g+LightSourceBandBatch.time n g p m U D+350
def time (n g p m U D : ℕ) : ℕ :=
  LightSmallDivide.time (n-1) g+LightSourceBandBatch.time n g p m U D+500

structure Procs (P : Program) (pMain : ℕ) where
  pDivide : ℕ
  pBatch : ℕ
  divide : P[pDivide]? = some LightSmallDivide.body
  batch : LightSourceBandBatch.Procs P pBatch
  main : P[pMain]? = some (body pDivide pBatch)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem address_ends {pBatch : ℕ} (C : LightSourceBandBatch.Procs P pBatch)
    {μ : ℕ → ℤ} {src n g p m base U D K : ℕ} {shift : ℤ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+5 < lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ base) (hK : K=size n g)
    (hspace : LightSourceResidues.space (work base n g m) p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (LightSourceBandStep.word n g p m U D : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (src+j)=f j) (hvalues : ∀ j < n, |f j| ≤ (U : ℤ)) :
    Ends lim P d (addressBody pBatch)
      ⟨frame [src,n,g,p,m,shift,base,cap n g,K],μ⟩
      (addressTime n g p m U D) (fun σ =>
        σ.loc 0=(work base n g m : ℤ) ∧
        (∀ i < size n g, SourceBandData.At σ.mem f base n g p m shift i) ∧ Kept μ σ.mem base) := by
  subst K
  have hwork : work base n g m ≤ lim.space := by unfold LightSourceResidues.space at hspace; omega
  have hdata : data base n g ≤ work base n g m := data_le_hist base n g m (size n g)
  have hcapN : cap n g ≤ n := min_le_left _ _
  have hcapG : cap n g ≤ g := min_le_right _ _
  have hdataAddr : base+6*size n g ≤ lim.space := hdata.trans hwork
  have hcountprod : (6 : ℤ)*(size n g : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show 6*size n g ≤ lim.space by omega) :
      (6 : ℤ)*(size n g : ℤ) ≤ lim.space).trans hw
  have hstrideN : 3*m+1+2*cap n g ≤ LightSourceBandStep.word n g p m U D := by
    unfold LightSourceBandStep.word LightSourceResidues.word
    omega
  have hstrideZ : (3 : ℤ)*(m : ℤ)+1+2*(cap n g : ℤ) ≤ lim.word :=
    (by exact_mod_cast hstrideN : (3 : ℤ)*(m : ℤ)+1+2*(cap n g : ℤ) ≤
      (LightSourceBandStep.word n g p m U D : ℤ)).trans hword
  have h32 : (32 : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show 32 ≤ LightSourceBandStep.word n g p m U D by
      unfold LightSourceBandStep.word LightSourceResidues.word; omega)).trans hword
  have hworkProd : (size n g : ℤ)*(stride n g m : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show size n g*stride n g m ≤ lim.space by unfold work hist at hwork; omega) :
      (size n g : ℤ)*(stride n g m : ℤ) ≤ lim.space).trans hw
  have hworkProdN : (0 : ℤ) ≤ (size n g : ℤ)*(stride n g m : ℤ) := by positivity
  have hworkAddr : (data base n g : ℤ)+(size n g : ℤ)*(stride n g m : ℤ) ≤ lim.word :=
    (by exact_mod_cast hwork :
      (data base n g : ℤ)+(size n g : ℤ)*(stride n g m : ℤ) ≤ lim.space).trans hw
  unfold addressBody addressTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (data base n g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, data, ]; first | omega | (ring_nf; omega)) | omega | (simp [data] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, data] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stride n g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stride, ]; first | omega | (ring_nf; omega)) | omega | (simp [stride] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, stride] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work base n g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, work, hist, ]; first | omega | (ring_nf; omega)) | omega | (simp [work, hist] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, work, hist] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hrun := C.meets (d := d+1) (μ := μ) (src := src) (n := n) (g := g) (p := p) (m := m)
    (base := base) (U := U) (D := D) (shift := shift)
    f hw (by omega) hg hp hm hsrc hspace hshift hword hread hvalues
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro r ν ⟨stored,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work base n g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,stored,kept⟩

theorem count_ends {pDivide pBatch : ℕ} (hdivide : P[pDivide]? = some LightSmallDivide.body)
    (C : LightSourceBandBatch.Procs P pBatch)
    {μ : ℕ → ℤ} {src n g p m base U D K : ℕ} {shift : ℤ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+5 < lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ base) (hK : K=cap n g)
    (hspace : LightSourceResidues.space (work base n g m) p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (LightSourceBandStep.word n g p m U D : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (src+j)=f j) (hvalues : ∀ j < n, |f j| ≤ (U : ℤ)) :
    Ends lim P d (countBody pDivide pBatch)
      ⟨frame [src,n,g,p,m,shift,base,K],μ⟩
      (countTime n g p m U D) (fun σ =>
        σ.loc 0=(work base n g m : ℤ) ∧
        (∀ i < size n g, SourceBandData.At σ.mem f base n g p m shift i) ∧ Kept μ σ.mem base) := by
  subst K
  have hwordN : ((n+g+2 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show n+g+2 ≤ LightSourceBandStep.word n g p m U D by
      unfold LightSourceBandStep.word; omega)).trans hword
  have hcount := size_le n g
  have haddressTime : addressTime n g p m U D=LightSourceBandBatch.time n g p m U D+250 := rfl
  unfold countBody countTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ) < (n : ℤ)) (fun hn => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hnN : n ≠ 0 := by omega
    have hmval : size n g=(n-1)/g+1 := by simp [size,hnN]
    have hdiv := LightSmallDivide.meets (d := d+1) (a := n-1) (b := g) hdivide μ
      ((Int.ofNat_le.mpr (by omega : n-1+g+2 ≤ n+g+2)).trans hwordN)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hdiv _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hdiv ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro q ν ⟨hq,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size n g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmval, hq, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmval, hq] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmval, hq] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus (refine Ends.pieceLast (address_ends C f hw hd hg hp hm hsrc rfl hspace hshift hword hread hvalues) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hnN : n=0 := by omega
    have hzero : 0=size n g := by simp [size,hnN]
    (focus (refine Ends.pieceLast (address_ends C (K := 0) f hw hd hg hp hm hsrc hzero hspace hshift hword hread hvalues) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {src n g p m base U D : ℕ} {shift : ℤ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+5 < lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ base)
    (hspace : LightSourceResidues.space (work base n g m) p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (LightSourceBandStep.word n g p m U D : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (src+j)=f j) (hvalues : ∀ j < n, |f j| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,n,g,p,m,shift,base] μ (time n g p m U D) (fun r ν =>
      r=(work base n g m : ℤ) ∧
      (∀ i < size n g, SourceBandData.At ν f base n g p m shift i) ∧ Kept μ ν base) := by
  have hwordN : ((n+g+2 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show n+g+2 ≤ LightSourceBandStep.word n g p m U D by
      unfold LightSourceBandStep.word; omega)).trans hword
  have hcountTime : countTime n g p m U D=
      LightSmallDivide.time (n-1) g+LightSourceBandBatch.time n g p m U D+350 := rfl
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((n : ℤ) < (g : ℤ)) (fun hsmall => ?_) (fun hsmall => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hcap : n=cap n g := by unfold cap; omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus (refine Ends.pieceLast (count_ends C.divide C.batch (K := n) f hw hd hg hp hm hsrc hcap hspace hshift hword hread hvalues) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  · have hcap : g=cap n g := by unfold cap; omega
    (focus (refine Ends.pieceLast (count_ends C.divide C.batch (K := g) f hw hd hg hp hm hsrc hcap hspace hshift hword hread hvalues) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))

theorem time_bound (n g p m U D : ℕ) (hg : 0 < g) :
    time n g p m U D ≤ 1016*n*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+
      size n g*(233*m+1713)+560 := by
  have hb := LightSourceBandBatch.time_bound n g p m U D hg
  have hdiv : LightSmallDivide.time (n-1) g ≤ 20*n+40 := by
    have hh := Nat.div_le_self (n-1) g
    unfold LightSmallDivide.time
    omega
  have hn : n ≤ n*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  unfold time
  nlinarith

end ThreeSum.LightSourceBandSetup
end

section
/-! unit: Submission.ThreeSum.SourceBandCosts (from Submission/Submission/ThreeSum/SourceBandCosts.lean) -/

/-! # Finite charge of the actual original-band histogram and bucket catalog -/

namespace ThreeSum.SourceBandCosts

open Scales TrimScales StageBounds CostLedger BandScales LocalCoverBounds

theorem choose_mul_le (L K N M : ℕ) : L.choose K*N.choose M ≤ (L+N).choose (K+M) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ×ℕ => L.choose ij.1*N.choose ij.2)
    (fun _ _ => Nat.zero_le _) (by simp : (K,M) ∈ Finset.HasAntidiagonal.antidiagonal (K+M))

theorem choose_pow_le (L K J : ℕ) : (L.choose K)^J ≤ (J*L).choose (J*K) := by
  induction J with
  | zero => simp
  | succ J ih =>
    calc
      _ = (L.choose K)^J*L.choose K := pow_succ _ _
      _ ≤ (J*L).choose (J*K)*L.choose K := Nat.mul_le_mul_right _ ih
      _ ≤ (J*L+L).choose (J*K+K) := choose_mul_le _ _ _ _
      _ = _ := by simp only [Nat.succ_mul]

theorem typedOutputs_le_fullOutputs (n : ℕ) : typedOutputs n ≤ fullOutputs n := by
  have h := choose_pow_le (256*muZero n) (muZero n) (blockCount (inputBits n))
  have hwidth : blockCount (inputBits n)*(256*muZero n)=256*mu n := by
    unfold mu muZero totalSize
    ring
  have hcut : blockCount (inputBits n)*muZero n=mu n := rfl
  rw [hwidth,hcut] at h
  exact h

theorem four_le_scheduleSize (h : ℕ) : 4 ≤ GlobalEncoding.scheduleSize h := by
  unfold GlobalEncoding.scheduleSize LocalHashMoments.scheduleLength
  calc
    4 ≤ 320 := by decide
    _ ≤ 320*(2*h+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

theorem localPrime_le_four_outputs (h : ℕ) : localPrime h ≤ 4*outputCount (512*h) h := by
  have ho : 2^(2*h) ≤ outputCount (512*h) h := by
    by_cases hz : h=0
    · simp [hz,outputCount]
    · exact (concrete_output_gt_pow (by omega)).le
  have hu := localPrime_sq_upper h
  have hm := Nat.mul_le_mul_left (16*outputCount (512*h) h) ho
  nlinarith

theorem modulus_le_global_outputs (h J : ℕ) :
    BlockSourceEncoding.modulus h J ≤ GlobalEncoding.scheduleSize h^J*
      (J*(512*h)).choose (J*(2*h)) := by
  have hl : localPrime h ≤ GlobalEncoding.scheduleSize h*outputCount (512*h) h :=
    (localPrime_le_four_outputs h).trans (Nat.mul_le_mul_right _ (four_le_scheduleSize h))
  have hp := Nat.pow_le_pow_left hl J
  rw [mul_pow] at hp
  unfold BlockSourceEncoding.modulus
  exact hp.trans (Nat.mul_le_mul_left _ (choose_pow_le (512*h) (2*h) J))

theorem modulus_le_tableCount (n : ℕ) :
    BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n)) ≤ tableCount n := by
  have hm := modulus_le_global_outputs (microHalf (inputBits n)) (blockCount (inputBits n))
  have hc : blockCount (inputBits n)*(2*microHalf (inputBits n))=mu n := by
    rw [Nat.mul_comm,BlockSourceSharing.cutoff_eq]
  rw [BlockSourceSharing.width_eq,hc] at hm
  change LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n))*fullOutputs n ≥ _ at hm
  rw [BlockSourceCatalogCosts.count_eq_scheduleCount] at hm
  exact hm

theorem bandSize_le_fullOutputs (n : ℕ) : bandSize n ≤ fullOutputs n := by
  have hb : bandSize n ≤ bandRoot n := by
    apply (ceilDiv_le_iff_le_mul (a := bandDivisor n) (bandDivisor_pos n)).mpr
    exact Nat.le_mul_of_pos_left _ (bandDivisor_pos n)
  have hr : bandRoot n ≤ typedOutputs n := by
    have hs := Nat.sqrt_le_self (typedOutputs n-1)
    have hp := typedOutputs_pos n
    unfold bandRoot rootCeiling
    omega
  exact hb.trans (hr.trans (typedOutputs_le_fullOutputs n))

theorem scheduleCount_pos (n : ℕ) : 0 < scheduleCount n := by
  unfold scheduleCount replicatedHalf
  exact pow_pos (localLength_pos _) _

theorem bands_outputs_le_encoderCount (n : ℕ) : bandCount n*fullOutputs n ≤ encoderCount n := by
  have hs : 1 ≤ scheduleCount n := scheduleCount_pos n
  calc
    _ ≤ bandCount n*scheduleCount n*fullOutputs n := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_right (fullOutputs n) (Nat.mul_le_mul_left (bandCount n) hs)
    _ ≤ 2*(bandCount n*scheduleCount n*fullOutputs n) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by unfold encoderCount; ring

theorem input_le_encoderCount (n : ℕ) : n ≤ encoderCount n := by
  calc
    _ ≤ bandSize n*bandCount n := (bandCount_mul_bounds n).1
    _ ≤ fullOutputs n*bandCount n := Nat.mul_le_mul_right _ (bandSize_le_fullOutputs n)
    _ = bandCount n*fullOutputs n := Nat.mul_comm _ _
    _ ≤ _ := bands_outputs_le_encoderCount n

theorem bands_modulus_le_encoderCount (n : ℕ) :
    bandCount n*BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n)) ≤ encoderCount n := by
  calc
    _ ≤ bandCount n*tableCount n := Nat.mul_le_mul_left _ (modulus_le_tableCount n)
    _ ≤ 2*(bandCount n*tableCount n) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by unfold tableCount encoderCount; ring

theorem bands_le_encoderCount (n : ℕ) : bandCount n ≤ encoderCount n := by
  calc
    _ ≤ bandCount n*BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n)) :=
      Nat.le_mul_of_pos_right _ (BlockSourceEncoding.modulus_pos _ _)
    _ ≤ _ := bands_modulus_le_encoderCount n

theorem size_le_bandCount {N n : ℕ} (hN : N ≤ n) : BandPartition.size N (bandSize n) ≤ bandCount n := by
  apply (BandPartition.size_mono hN).trans
  by_cases hn : n=0
  · simp [hn,BandPartition.size]
  · have hg := bandSize_pos n
    have hb := (bandCount_mul_bounds n).1
    have hb' : n ≤ bandCount n*bandSize n := by simpa only [Nat.mul_comm] using hb
    have hd : (n-1)/bandSize n < bandCount n :=
      (Nat.div_lt_iff_lt_mul hg).mpr (by omega)
    simp only [BandPartition.size,if_neg hn]
    omega

theorem time_le_encoderCount {N n p U D : ℕ} (hN : N ≤ n) :
    LightSourceBandSetup.time N (bandSize n) p
      (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) U D ≤
      (1016*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+1946)*encoderCount n+560 := by
  have ht := LightSourceBandSetup.time_bound N (bandSize n) p
    (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) U D (bandSize_pos n)
  have hn := hN.trans (input_le_encoderCount n)
  have hb := size_le_bandCount hN
  have hm := (Nat.mul_le_mul_right
    (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) hb).trans
      (bands_modulus_le_encoderCount n)
  have hbc := hb.trans (bands_le_encoderCount n)
  have hscan := Nat.mul_le_mul_left 1016 (Nat.mul_le_mul_right
    (Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1) hn)
  nlinarith

theorem persistent_space_le_encoderCount {base N n : ℕ} (hN : N ≤ n) :
    SourceBandLayout.work base N (bandSize n)
      (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) ≤
      base+14*encoderCount n := by
  have hs := SourceBandLayout.work_bound base N (bandSize n)
    (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) (bandSize_pos n)
  have hn := hN.trans (input_le_encoderCount n)
  have hb := size_le_bandCount hN
  have hm := (Nat.mul_le_mul_right
    (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) hb).trans
      (bands_modulus_le_encoderCount n)
  have hbc := hb.trans (bands_le_encoderCount n)
  nlinarith

end ThreeSum.SourceBandCosts
end

section
/-! unit: Submission.ThreeSum.LightSourceBandProgram (from Submission/Submission/ThreeSum/LightSourceBandProgram.lean) -/

/-! # Closed original-band histogram and physical bucket program -/

namespace ThreeSum.LightSourceBandProgram

open Light

def program : Program :=
  LightSourceBucketOriginal.program ++
    [LightSourceBandStep.body 0,LightSourceBandBatch.body 9,
      LightSmallDivide.body,LightSourceBandSetup.body 11 10]

def originalProcs : LightSourceBucketOriginal.Procs program 0 :=
  ⟨1,6,⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,⟨7,8,rfl,rfl,rfl⟩,rfl⟩

def programProcs : LightSourceBandSetup.Procs program 12 :=
  ⟨11,10,rfl,⟨9,⟨0,originalProcs,rfl⟩,rfl⟩,rfl⟩

theorem program_length : program.length=13 := rfl

end ThreeSum.LightSourceBandProgram
end

section
/-! unit: Submission.ThreeSum.LightSourceBandPair (from Submission/Submission/ThreeSum/LightSourceBandPair.lean) -/

/-!
# Actual B/C source catalogs from retained normalized headers

The program reads both physical lengths and band counts, and reads the C
shift from its supplied result cell. It constructs the B catalog with shift
zero, then the C catalog, then one shared empty histogram/offset row. The
eight-cell result header retains both catalog pointers and counts, the
empty-row pointer, the next free address, and both original lengths.
-/

namespace ThreeSum.LightSourceBandPair

open Light BandPartition SourceBandPairData

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

/-- Values B, endpoint header B, values C, endpoint header C, band size,
prime, residue count, selected-shift cell, and result header. -/
def body (pSetup pFill : ℕ) : Stmt :=
  (Stmt.seq (
  .set 9 (M (v 1)) ) (Stmt.seq (
  .set 10 (M (v 3)) ) (Stmt.seq (
  .set 11 (M (v 7)) ) (Stmt.seq (
  .set 12 (M ((Expr.op Op.add (v 1 ) ( k 1)))) ) (Stmt.seq (
  .set 13 (M ((Expr.op Op.add (v 3 ) ( k 1)))) ) (Stmt.seq (
  .set 14 ((Expr.op Op.add (v 8 ) ( k 8))) ) (Stmt.seq (
  .call pSetup [v 0,v 9,v 4,v 5,v 6,k 0,v 14] 15 ) (Stmt.seq (
  .call pSetup [v 2,v 10,v 4,v 5,v 6,v 11,v 15] 16 ) (Stmt.seq (
  .call pFill [v 16,(Expr.op Op.add (v 6 ) ( k 1)),k 0] 17 ) (Stmt.seq (
  .set 18 ((Expr.op Op.add (Expr.op Op.add (v 16 ) ( v 6 )) ( k 1))) ) (Stmt.seq (
  .store (v 8) (v 14) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 8 ) ( k 1))) (v 12) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 8 ) ( k 2))) (v 15) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 8 ) ( k 3))) (v 13) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 8 ) ( k 4))) (v 16) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 8 ) ( k 5))) (v 18) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 8 ) ( k 6))) (v 9) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 8 ) ( k 7))) (v 10) ) (
  .set 0 (v 18)
)))))))))))))))))))

def time (NL NR g p m U D : ℕ) : ℕ :=
  LightSourceBandSetup.time NL g p m U D+LightSourceBandSetup.time NR g p m U D+
    fillTime (m+1)+2000

def space (base NL NR g p m U D : ℕ) : ℕ :=
  LightSourceResidues.space (next base NL NR g m) p U D

def word (NL NR g p m U D : ℕ) : ℕ :=
  max (LightSourceBandStep.word NL g p m U D) (LightSourceBandStep.word NR g p m U D)+16

structure Procs (P : Program) (pMain : ℕ) where
  pSetup : ℕ
  pFill : ℕ
  setup : LightSourceBandSetup.Procs P pSetup
  fill : P[pFill]?=some fillBody
  main : P[pMain]?=some (body pSetup pFill)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {srcL headL srcR headR shiftCell base NL NR g p m U D : ℕ} {shift : ℤ}
    (fL fR : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+6 < lim.depth)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 < m)
    (hsrcL : srcL+NL ≤ base) (hsrcR : srcR+NR ≤ base)
    (hheadL : headL+2 ≤ base) (hheadR : headR+2 ≤ base) (hshiftCell : shiftCell < base)
    (hspace : space base NL NR g p m U D ≤ lim.space)
    (hword : (word NL NR g p m U D : ℤ) ≤ lim.word)
    (hshift : |shift| ≤ (D : ℤ))
    (hlenL : μ headL=(NL : ℤ)) (hlenR : μ headR=(NR : ℤ))
    (hcountL : μ (headL+1)=(size NL g : ℤ)) (hcountR : μ (headR+1)=(size NR g : ℤ))
    (hshiftRead : μ shiftCell=shift)
    (hreadL : ∀ j < NL, μ (srcL+j)=fL j) (hreadR : ∀ j < NR, μ (srcR+j)=fR j)
    (hvaluesL : ∀ j < NL, |fL j| ≤ (U : ℤ)) (hvaluesR : ∀ j < NR, |fR j| ≤ (U : ℤ)) :
    Meets lim P pMain d [srcL,headL,srcR,headR,g,p,m,shiftCell,base] μ
      (time NL NR g p m U D) (fun r ν =>
        r=(next base NL NR g m : ℤ) ∧
        Stored ν fL fR base NL NR g p m shift ∧ Kept μ ν base) := by
  have ho := ordered base NL NR g m
  have hs : next base NL NR g m ≤ lim.space := by
    unfold space LightSourceResidues.space at hspace
    omega
  have hwl : (LightSourceBandStep.word NL g p m U D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_left _ _).trans (Nat.le_add_right _ 16))).trans hword
  have hwr : (LightSourceBandStep.word NR g p m U D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_right _ _).trans (Nat.le_add_right _ 16))).trans hword
  have hnL : (NL : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightSourceBandStep.word; omega)).trans hwl
  have hnR : (NR : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightSourceBandStep.word; omega)).trans hwr
  have hcL := (Int.ofNat_le.mpr (size_le NL g)).trans hnL
  have hcR := (Int.ofNat_le.mpr (size_le NR g)).trans hnR
  have hD : (D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightSourceBandStep.word LightSourceResidues.word; omega)).trans hwl
  have hshiftW : |shift| ≤ lim.word := hshift.trans hD
  have h8 : (8 : ℤ) ≤ lim.word := by unfold word at hword; omega
  have hleftAddr : base+8 ≤ lim.space := by change leftBase base ≤ lim.space; omega
  have hm1 : m+1 ≤ lim.space := by unfold next at hs; omega
  have hnextAddr : (SourceBandLayout.work (rightBase base NL g m) NR g m : ℤ)+(m : ℤ)+1 ≤ lim.word :=
    (by exact_mod_cast hs :
      (SourceBandLayout.work (rightBase base NL g m) NR g m : ℤ)+(m : ℤ)+1 ≤ lim.space).trans hw
  have hspaceL : LightSourceResidues.space (rightBase base NL g m) p U D ≤ lim.space := by
    unfold space LightSourceResidues.space at hspace
    unfold LightSourceResidues.space
    omega
  have hspaceR : LightSourceResidues.space (zeroBase base NL NR g m) p U D ≤ lim.space := by
    unfold space LightSourceResidues.space at hspace
    unfold LightSourceResidues.space
    omega
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (NL : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlenL, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlenL] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlenL] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (NR : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlenR, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlenR] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlenR] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen shift ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hshiftRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hshiftRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hshiftRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size NL g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountL, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountL] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountL] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size NR g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcountR, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcountR] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcountR] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (leftBase base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, leftBase, ]; first | omega | (ring_nf; omega)) | omega | (simp [leftBase] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, leftBase] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hrunL := C.setup.meets (d := d+1) (μ := μ) (src := srcL) (n := NL)
    (g := g) (p := p) (m := m) (base := leftBase base) (U := U) (D := D) (shift := 0)
    fL hw (by omega) hg hp hm (by unfold leftBase; omega) hspaceL (by simp) hwl hreadL hvaluesL
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunL _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunL ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro rL ν₁ ⟨hrL,left,keptL⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrL' : rL=(rightBase base NL g m : ℤ) := hrL
  have hreadR' : ∀ j < NR, ν₁ (srcR+j)=fR j := by
    intro j hj
    exact (keptL _ (by unfold leftBase; omega)).trans (hreadR j hj)
  have hrunR := C.setup.meets (d := d+1) (μ := ν₁) (src := srcR) (n := NR)
    (g := g) (p := p) (m := m) (base := rightBase base NL g m) (U := U) (D := D) (shift := shift)
    fR hw (by omega) hg hp hm (by unfold leftBase at ho; omega) hspaceR hshift hwr hreadR' hvaluesR
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunR _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunR ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrL', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrL'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrL'] <;> omega)
      on_goal -1 => (rintro rR ν₂ ⟨hrR,right,keptR⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrR' : rR=(zeroBase base NL NR g m : ℤ) := hrR
  have hrunZero := fill_meets (d := d+1) (μ := ν₂) (dst := zeroBase base NL NR g m)
    (n := m+1) (x := 0) C.fill hw (by unfold next at hs; omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunZero _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunZero ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrR', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrR'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrR'] <;> omega)
      on_goal -1 => (rintro unused ν₃ ⟨filled,keptZero⟩; try with_unfolding_none refine Ends.skip ?_))
  have Kzero : Kept ν₂ ν₃ (zeroBase base NL NR g m) := fun a ha => keptZero a (Or.inl ha)
  have Hdata : Data ν₃ fL fR base NL NR g p m shift := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact ((left i hi).of_kept hm hi keptR (by rfl)).of_kept hm hi Kzero
        (by change rightBase base NL g m ≤ zeroBase base NL NR g m; omega)
    · intro i hi
      exact (right i hi).of_kept hm hi Kzero (by rfl)
    · intro r hr
      exact (filled r (by simpa using (show r < m+1 by omega))).trans (List.getElem_replicate ..)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (next base NL NR g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, next, hrR', ]; first | omega | (ring_nf; omega)) | omega | (simp [next, hrR'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, next, hrR'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen base (leftBase base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+1) (size NL g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+2) (rightBase base NL g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrL', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrL'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrL'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+3) (size NR g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+4) (zeroBase base NL NR g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrR', ]; first | omega | (ring_nf; omega)) | omega | (simp [hrR'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrR'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+5) (next base NL NR g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+6) (NL : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (base+7) (NR : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (next base NL NR g m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  let ν₄ := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update ν₃ base
      (leftBase base : ℤ)) (base+1) (size NL g : ℤ)) (base+2) (rightBase base NL g m : ℤ))
      (base+3) (size NR g : ℤ)) (base+4) (zeroBase base NL NR g m : ℤ))
      (base+5) (next base NL NR g m : ℤ)) (base+6) (NL : ℤ)) (base+7) (NR : ℤ)
  have hrest : ∀ a, base+8 ≤ a → ν₄ a=ν₃ a := by
    intro a ha
    dsimp only [ν₄]
    repeat' rw [Function.update_of_ne (by omega)]
  refine ⟨rfl,⟨Hdata.transfer hm hrest,?_⟩,?_⟩
  · intro i hi
    have hi' : i < 8 := by simpa only [header,List.length_cons,List.length_nil] using hi
    change ν₄ (base+i)=(header base NL NR g m)[i]
    interval_cases i <;> simp [ν₄,header]
  · intro a ha
    change ν₄ a=μ a
    dsimp only [ν₄]
    repeat' rw [Function.update_of_ne (by omega)]
    exact (Kzero a (by unfold leftBase at ho; omega)).trans
      ((keptR a (by unfold leftBase at ho; omega)).trans (keptL a (by unfold leftBase; omega)))

def program : Program := LightSourceBandProgram.program ++ [body 12 5]

def setupProcs : LightSourceBandSetup.Procs program 12 :=
  ⟨11,10,rfl,⟨9,⟨0,⟨1,6,⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,⟨7,8,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def programProcs : Procs program 13 := ⟨12,5,setupProcs,rfl,rfl⟩

theorem program_length : program.length=14 := rfl

end ThreeSum.LightSourceBandPair
end

section
/-! unit: Submission.ThreeSum.SourceBandPairCosts (from Submission/Submission/ThreeSum/SourceBandPairCosts.lean) -/

/-! # Finite cost of both actual original-band catalogs and empty padding -/

namespace ThreeSum.SourceBandPairCosts

open Scales TrimScales StageBounds CostLedger BandScales SourceBandPairData

theorem time_bound (NL NR g p m U D : ℕ) (hg : 0 < g) :
    LightSourceBandPair.time NL NR g p m U D ≤
      1016*(NL+NR)*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+
      (BandPartition.size NL g+BandPartition.size NR g)*(233*m+1713)+13*m+3139 := by
  have hl := LightSourceBandSetup.time_bound NL g p m U D hg
  have hr := LightSourceBandSetup.time_bound NR g p m U D hg
  unfold LightSourceBandPair.time Light.fillTime
  nlinarith

theorem next_bound (base NL NR g m : ℕ) (hg : 0 < g) :
    next base NL NR g m ≤ base+4*(NL+NR)+
      (BandPartition.size NL g+BandPartition.size NR g)*(3*m+7)+m+9 := by
  have hl := SourceBandLayout.work_bound (leftBase base) NL g m hg
  have hr := SourceBandLayout.work_bound (rightBase base NL g m) NR g m hg
  change rightBase base NL g m ≤ _ at hl
  change zeroBase base NL NR g m ≤ _ at hr
  unfold next leftBase at *
  nlinarith

theorem tableCount_le_encoderCount {n : ℕ} (hn : 0 < n) : tableCount n ≤ encoderCount n := by
  have hb : 0 < bandCount n := by
    have hp := (bandCount_mul_bounds n).1
    by_contra h
    have hz : bandCount n=0 := by omega
    rw [hz,Nat.mul_zero] at hp
    omega
  calc
    _ ≤ bandCount n*tableCount n := Nat.le_mul_of_pos_left _ hb
    _ ≤ 2*(bandCount n*tableCount n) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by unfold tableCount encoderCount; ring

theorem modulus_le_encoderCount {n : ℕ} (hn : 0 < n) :
    BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n)) ≤ encoderCount n :=
  (SourceBandCosts.modulus_le_tableCount n).trans (tableCount_le_encoderCount hn)

theorem time_le_encoderCount {NL NR n p U D : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceBandPair.time NL NR (bandSize n) p
      (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) U D ≤
      (2032*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+3905)*encoderCount n+3139 := by
  have hl := SourceBandCosts.time_le_encoderCount (p := p) (U := U) (D := D) hNL
  have hr := SourceBandCosts.time_le_encoderCount (p := p) (U := U) (D := D) hNR
  have hm := modulus_le_encoderCount hn
  unfold LightSourceBandPair.time Light.fillTime
  nlinarith

theorem next_le_encoderCount {base NL NR n : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    next base NL NR (bandSize n)
      (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) ≤
      base+29*encoderCount n+9 := by
  have hl := SourceBandCosts.persistent_space_le_encoderCount (base := leftBase base) hNL
  have hr := SourceBandCosts.persistent_space_le_encoderCount
    (base := rightBase base NL (bandSize n)
      (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n)))) hNR
  have hm := modulus_le_encoderCount hn
  change rightBase base NL (bandSize n) _ ≤ _ at hl
  change zeroBase base NL NR (bandSize n) _ ≤ _ at hr
  unfold next leftBase at *
  omega

end ThreeSum.SourceBandPairCosts
end

section
/-! unit: Submission.ThreeSum.SourceBandBanksCosts (from Submission/Submission/ThreeSum/SourceBandBanksCosts.lean) -/

/-! # Exact shared construction counts and finite encoder charge -/

namespace ThreeSum.SourceBandBanksCosts

open Scales TrimScales StageBounds CostLedger BandScales SubsetAddress

def familyCount (NL NR g h J : ℕ) : ℕ :=
  2*SourceBandPairSlices.count NL NR g*LightBlockSourceCatalog.count h J

def stageCells (NL NR g h J cut : ℕ) : ℕ :=
  familyCount NL NR g h J*LightBlockSourceBatchLayout.family (J*(512*h)) cut

theorem stageCells_eq (NL NR g h J cut : ℕ) :
    stageCells NL NR g h J cut=
      2*SourceBandPairSlices.count NL NR g*LightBlockSourceCatalog.count h J*
        (J*(512*h)+1)*downsetCap (J*(512*h)) cut := by
  unfold stageCells familyCount LightBlockSourceBatchLayout.family
  ring

theorem count_le_bandCount {NL NR n : ℕ} (hNL : NL ≤ n) (hNR : NR ≤ n) :
    SourceBandPairSlices.count NL NR (bandSize n) ≤ bandCount n :=
  max_le (SourceBandCosts.size_le_bandCount hNL) (SourceBandCosts.size_le_bandCount hNR)

theorem familyCount_le {NL NR n : ℕ} (hNL : NL ≤ n) (hNR : NR ≤ n) :
    familyCount NL NR (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n)) ≤
      2*bandCount n*scheduleCount n := by
  unfold familyCount
  rw [BlockSourceCatalogCosts.count_eq_scheduleCount]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (count_le_bandCount hNL hNR))

theorem stageCells_le_encoderCount {NL NR n : ℕ} (hNL : NL ≤ n) (hNR : NR ≤ n) :
    stageCells NL NR (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      (256*mu n+1)*(mu n+1)*encoderCount n := by
  have hf := familyCount_le hNL hNR
  unfold stageCells
  rw [BlockSourceSharing.width_eq]
  have hm := Nat.mul_le_mul_right (LightBlockSourceBatchLayout.family (256*mu n) (mu n)) hf
  have he : 2*bandCount n*scheduleCount n*LightBlockSourceBatchLayout.family (256*mu n) (mu n)=
      BlockSourceCatalogCosts.stageCellCount n := by
    unfold BlockSourceCatalogCosts.stageCellCount
    rw [BlockSourceCatalogCosts.stageFamilyCount_eq]
  exact (hm.trans_eq he).trans (BlockSourceCatalogCosts.stageCellCount_le_encoderCount n)

theorem bandCount_pos {n : ℕ} (hn : 0 < n) : 0 < bandCount n := by
  have hp := (bandCount_mul_bounds n).1
  by_contra h
  have hz : bandCount n=0 := by omega
  rw [hz,Nat.mul_zero] at hp
  omega

theorem time_le_encoderCount {NL NR n : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceBandBanks.time NL NR (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      (LightBlockSourceCatalogProgram.factor (microHalf (inputBits n)) (blockCount (inputBits n))*(256*mu n+2)+1300)*
        encoderCount n+1220 := by
  have hcount := count_le_bandCount hNL hNR
  have hpos := bandCount_pos hn
  have hrows := Nat.le_mul_of_pos_left
    (LightSourceOccurrenceArray.time
      (LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n)))
      (blockCount (inputBits n))) hpos
  have hbatch := Nat.mul_le_mul_right
    (LightBlockSourceBatch.time
      (LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n)))
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n)) hcount
  have ht : LightSourceBandBanks.time NL NR (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      BlockSourceCatalogCosts.work n+1300*bandCount n+1220 := by
    unfold LightSourceBandBanks.time LightSourceBandBankBatch.time LightSourceBandBankStep.time
      BlockSourceCatalogCosts.work LightBlockSourceCatalog.time
    nlinarith
  have hw := BlockSourceCatalogCosts.work_le_encoderCount n
  have hb := SourceBandCosts.bands_le_encoderCount n
  nlinarith

theorem overhead_bound (h J : ℕ) : LightBlockSourceRetainedHost.space 0 h J ≤
    J+2*(J*(512*h))+(J*(512*h)+1)^2+
      Nat.log 2 ((512*h)*LocalCoverBounds.localPrime h+1)+
      Nat.log 2 (LightBlockSourceBuild.endpointBound h J+1)+20 := by
  unfold LightBlockSourceRetainedHost.space LightSourcePreparation.space LightBlockSourceHashes.space
    LightSourceMaskFlags.space LightSourceRetainedStages.space LightPascal.tableSize
  omega

theorem span_eq (h J cut : ℕ) : SourceBandBankLayout.span h J cut=
    LightBlockSourceCatalog.count h J*(LightBlockSourceBatchLayout.stride (J*(512*h)) cut+2)+
      downsetCap (J*(512*h)) cut+J*(512*h)+2+LightBlockSourceRetainedHost.space 0 h J := by
  unfold SourceBandBankLayout.span
  have h := SourceBandBankLayout.host_space_add
    (LightBlockSourceBatchLayout.work 0 (LightBlockSourceCatalog.count h J) (J*(512*h)) cut) 0 h J
  simp only [Nat.add_zero] at h
  rw [h,BlockSourceCatalogCosts.work_address]
  omega

theorem finish_eq (base NL NR g h J cut : ℕ) :
    SourceBandBankData.finish base NL NR g h J cut=
      base+5+SourceBandPairSlices.count NL NR g*SourceBandBankLayout.span h J cut := rfl

def storageFactor (n : ℕ) : ℕ :=
  (blockCount (inputBits n)+2*(256*mu n)+7)*(256*mu n+2)+mu n+256*mu n+3+
    LightBlockSourceRetainedHost.space 0 (microHalf (inputBits n)) (blockCount (inputBits n))

theorem span_count_le_encoderCount {G n : ℕ} (hG : G ≤ bandCount n) :
    G*SourceBandBankLayout.span (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      storageFactor n*encoderCount n := by
  have hslot : G*scheduleCount n*(LightBlockSourceBatchLayout.stride (256*mu n) (mu n)+2) ≤
      (blockCount (inputBits n)+2*(256*mu n)+7)*(256*mu n+2)*encoderCount n := by
    apply le_trans (b := BlockSourceCatalogCosts.catalogCells n)
    · calc
        _ ≤ bandCount n*scheduleCount n*(LightBlockSourceBatchLayout.stride (256*mu n) (mu n)+2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hG)
        _ ≤ bandCount n*scheduleCount n*(blockCount (inputBits n)+LightBlockSourceBatchLayout.stride (256*mu n) (mu n)+2) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := rfl
    · exact BlockSourceCatalogCosts.catalogCells_le_encoderCount n
  have hGF : G*fullOutputs n ≤ encoderCount n :=
    (Nat.mul_le_mul_right _ hG).trans (SourceBandCosts.bands_outputs_le_encoderCount n)
  have hGK : G*downsetCap (256*mu n) (mu n) ≤ (mu n+1)*encoderCount n := by
    calc
      _ ≤ G*((mu n+1)*fullOutputs n) := Nat.mul_le_mul_left _ (BlockSourceSharing.downset_le_fullOutputs n)
      _ = (mu n+1)*(G*fullOutputs n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hGF
  have hGE := hG.trans (SourceBandCosts.bands_le_encoderCount n)
  have hother := Nat.mul_le_mul_right
    (256*mu n+2+LightBlockSourceRetainedHost.space 0 (microHalf (inputBits n)) (blockCount (inputBits n))) hGE
  calc
    _ = G*scheduleCount n*(LightBlockSourceBatchLayout.stride (256*mu n) (mu n)+2)+
        G*downsetCap (256*mu n) (mu n)+
        G*(256*mu n+2+LightBlockSourceRetainedHost.space 0 (microHalf (inputBits n)) (blockCount (inputBits n))) := by
      rw [span_eq,BlockSourceCatalogCosts.count_eq_scheduleCount,BlockSourceSharing.width_eq]
      ring
    _ ≤ (blockCount (inputBits n)+2*(256*mu n)+7)*(256*mu n+2)*encoderCount n+
        (mu n+1)*encoderCount n+
        encoderCount n*(256*mu n+2+LightBlockSourceRetainedHost.space 0 (microHalf (inputBits n)) (blockCount (inputBits n))) :=
      Nat.add_le_add (Nat.add_le_add hslot hGK) hother
    _ = _ := by unfold storageFactor; ring

theorem finish_le_encoderCount {base NL NR n : ℕ} (hNL : NL ≤ n) (hNR : NR ≤ n) :
    SourceBandBankData.finish base NL NR (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      base+5+storageFactor n*encoderCount n := by
  rw [finish_eq]
  exact Nat.add_le_add_left (span_count_le_encoderCount (count_le_bandCount hNL hNR)) _

theorem space_le_encoderCount {base NL NR n : ℕ} (hn : 0 < n) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceBandBanks.space base NL NR (bandSize n) (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤
      base+storageFactor n*encoderCount n+Nat.log 2 (scheduleCount n+1)+7 := by
  have hf := finish_le_encoderCount (base := base) hNL hNR
  have hs := span_count_le_encoderCount (G := 1) (show 1 ≤ bandCount n from bandCount_pos hn)
  simp only [Nat.one_mul] at hs
  unfold LightSourceBandBanks.space LightOutputDecodeDigits.space
  rw [BlockSourceCatalogCosts.count_eq_scheduleCount]
  omega

end ThreeSum.SourceBandBanksCosts
end

section
/-! unit: Submission.ThreeSum.SourceControlLayout (from Submission/Submission/ThreeSum/SourceControlLayout.lean) -/

/-! # Arithmetic dimensions of the original shared source bank -/

namespace ThreeSum.SourceControlLayout

open GlobalEncoding LocalCoverBounds BlockSourceEncoding SubsetAddress

def scratch (J W logP logE : ℕ) : ℕ :=
  max (max (max ((W+1)^2+(W+1)) (logE+2)) (logP+5)) (J+1)

def stride (W K : ℕ) : ℕ := 5*K+2*W+4+2*(W+1)*K

def span (J W K S logP logE : ℕ) : ℕ :=
  S*stride W K+K+W+2+scratch J W logP logE

def word (J W K S logP logE : ℕ) : ℕ :=
  span J W K S logP logE+stride W K+J+W+K+S+logP+logE+(W+1)^2+30

theorem scratch_eq (h J : ℕ) :
    scratch J (J*(512*h)) (Nat.log 2 ((512*h)*localPrime h+1))
      (Nat.log 2 (LightBlockSourceBuild.endpointBound h J+1)) =
      LightBlockSourceRetainedHost.space 0 h J := by
  unfold scratch LightBlockSourceRetainedHost.space LightSourcePreparation.space
    LightBlockSourceHashes.space LightSourceMaskFlags.space LightSourceRetainedStages.space
    LightPascal.tableSize
  omega

theorem stride_eq (W cut : ℕ) :
    stride W (downsetCap W cut)=LightBlockSourceBatchLayout.stride W cut+2 := by
  unfold stride LightBlockSourceBatchLayout.stride LightBlockSourceBatchLayout.family
  ring

theorem span_eq (h J cut : ℕ) :
    span J (J*(512*h)) (downsetCap (J*(512*h)) cut) (LightBlockSourceCatalog.count h J)
      (Nat.log 2 ((512*h)*localPrime h+1)) (Nat.log 2 (LightBlockSourceBuild.endpointBound h J+1)) =
      SourceBandBankLayout.span h J cut := by
  unfold span
  rw [scratch_eq,stride_eq,SourceBandBanksCosts.span_eq]

def values (h J cut : ℕ) : List ℤ :=
  [downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,SourceBandBankLayout.span h J cut]

end ThreeSum.SourceControlLayout
end

section
/-! unit: Submission.ThreeSum.LightSourceControlsMax (from Submission/Submission/ThreeSum/LightSourceControlsMax.lean) -/

/-! # Scalar maximum for exact shared-bank dimensions -/

namespace ThreeSum.LightSourceControlsMax

open Light

def body : Stmt := .ite ((Cond.lt (v 0 ) ( v 1))) (.set 0 (v 1)) (.set 0 (v 0))

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p a b : ℕ} (hp : P[p]?=some body) (μ : ℕ → ℤ)
    (hword : ((max a b : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [a,b] μ 40 (fun r ν => r=((max a b : ℕ) : ℤ) ∧ ν=μ) := by
  have ha : (a : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hb : (b : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  apply Meets.of_body hp
  unfold body
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((a : ℤ) < (b : ℤ)) (fun hy => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hab : a ≤ b := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (b : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [max_eq_right hab],rfl⟩
  · have hba : b ≤ a := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (a : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [max_eq_left hba],rfl⟩

def program : Program := [body]

end ThreeSum.LightSourceControlsMax
end

section
/-! unit: Submission.ThreeSum.LightSourceControlsSpan (from Submission/Submission/ThreeSum/LightSourceControlsSpan.lean) -/

/-! # Actual arithmetic computation of the exact source-bank span -/

namespace ThreeSum.LightSourceControlsSpan

open Light SourceControlLayout

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

/-- J, total width, compact capacity, occurrence count, and the two
logarithms needed by the retained stage workspace. -/
def body (pMax : ℕ) : Stmt :=
  (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 1 ) ( k 1))) ) (Stmt.seq (
  .set 7 ((Expr.op Op.add ((Expr.op Op.mul (v 6 ) ( v 6)) ) ( v 6))) ) (Stmt.seq (
  .call pMax [v 7,(Expr.op Op.add (v 5 ) ( k 2))] 8 ) (Stmt.seq (
  .call pMax [v 8,(Expr.op Op.add (v 4 ) ( k 5))] 9 ) (Stmt.seq (
  .call pMax [v 9,(Expr.op Op.add (v 0 ) ( k 1))] 10 ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (Expr.op Op.add (Expr.op Op.add ((Expr.op Op.mul (k 5 ) ( v 2)) ) ( (Expr.op Op.mul (k 2 ) ( v 1)) )) ( k 4 )) ( (Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( v 6 )) ( v 2))))) ) (
  .set 0 ((Expr.op Op.add (Expr.op Op.add (Expr.op Op.add (Expr.op Op.add ((Expr.op Op.mul (v 3 ) ( v 11)) ) ( v 2 )) ( v 1 )) ( k 2 )) ( v 10)))
)))))))

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pMax J W K S logP logE : ℕ}
    (hmain : P[pMain]?=some (body pMax)) (hmax : P[pMax]?=some LightSourceControlsMax.body)
    (μ : ℕ → ℤ) (hd : d < lim.depth)
    (hword : (word J W K S logP logE : ℤ) ≤ lim.word) :
    Meets lim P pMain d [J,W,K,S,logP,logE] μ 1000
      (fun r ν => r=(span J W K S logP logE : ℤ) ∧ ν=μ) := by
  have hall (x : ℕ) (hx : x ≤ word J W K S logP logE) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hs : scratch J W logP logE ≤ word J W K S logP logE := by
    unfold word span
    omega
  have hu : (W+1)^2+(W+1) ≤ scratch J W logP logE :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hv : max ((W+1)^2+(W+1)) (logE+2) ≤ scratch J W logP logE :=
    (le_max_left _ _).trans (le_max_left _ _)
  have ht : max (max ((W+1)^2+(W+1)) (logE+2)) (logP+5) ≤ scratch J W logP logE :=
    le_max_left _ _
  have hstride : stride W K ≤ word J W K S logP logE := by unfold word; omega
  have hJ := hall J (by unfold word; omega)
  have hJ1 := hall (J+1) (by unfold word; omega)
  have h1 : (1 : ℤ) ≤ lim.word := hall 1 (by unfold word; omega)
  have hW := hall W (by unfold word; omega)
  have hK := hall K (by unfold word; omega)
  have hS := hall S (by unfold word; omega)
  have hP := hall logP (by unfold word; omega)
  have hE := hall logE (by unfold word; omega)
  have hW1 := hall (W+1) (by unfold word; omega)
  have hquad := hall ((W+1)^2) (by unfold word; omega)
  have hquad' : ((W : ℤ)+1)*((W : ℤ)+1) ≤ lim.word := by
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_two,Nat.cast_mul] using hquad
  have hquadNonneg : (0 : ℤ) ≤ ((W : ℤ)+1)*((W : ℤ)+1) := by positivity
  have huZ := hall ((W+1)^2+(W+1)) (hu.trans hs)
  have huZ' : ((W : ℤ)+1)*((W : ℤ)+1)+((W : ℤ)+1) ≤ lim.word := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_one,pow_two] using huZ
  have hvZ := hall (max ((W+1)^2+(W+1)) (logE+2)) (hv.trans hs)
  have htZ := hall (max (max ((W+1)^2+(W+1)) (logE+2)) (logP+5)) (ht.trans hs)
  have hsZ := hall (scratch J W logP logE) hs
  have h5K := hall (5*K) ((by unfold stride; omega : 5*K ≤ stride W K).trans hstride)
  have h2W := hall (2*W) ((by unfold stride; omega : 2*W ≤ stride W K).trans hstride)
  have h2W1 := hall (2*(W+1)) (by unfold word stride; omega)
  have hfamily := hall (2*(W+1)*K)
    ((by unfold stride; omega : 2*(W+1)*K ≤ stride W K).trans hstride)
  have hfamilyZ : (2 : ℤ)*((W : ℤ)+1)*(K : ℤ) ≤ lim.word := by exact_mod_cast hfamily
  have hfamilyNonneg : (0 : ℤ) ≤ (2 : ℤ)*((W : ℤ)+1)*(K : ℤ) := by positivity
  have hstrZ := hall (stride W K) hstride
  have hstrZ' : 5*(K : ℤ)+2*(W : ℤ)+4+2*((W : ℤ)+1)*(K : ℤ) ≤ lim.word := by
    simpa only [stride,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hstrZ
  have hresult := hall (span J W K S logP logE) (by unfold word; omega)
  have hresult' : (S : ℤ)*(stride W K : ℤ)+(K : ℤ)+(W : ℤ)+2+(scratch J W logP logE : ℤ) ≤ lim.word := by
    simpa only [span,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hresult
  have hprod := hall (S*stride W K) (by unfold word span; omega)
  have hprodZ : (S : ℤ)*(stride W K : ℤ) ≤ lim.word := by exact_mod_cast hprod
  have hprodNonneg : (0 : ℤ) ≤ (S : ℤ)*(stride W K : ℤ) := by positivity
  apply Meets.of_body hmain
  unfold body
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (W+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((W+1)^2+(W+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_two, ]; first | omega | (ring_nf; omega)) | omega | (simp [pow_two] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, pow_two] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hm₁ := LightSourceControlsMax.meets (d := d+1) hmax μ hvZ
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hm₁ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hm₁ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro r₁ ν₁ ⟨hr₁,hν₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₁
  have hm₂ := LightSourceControlsMax.meets (d := d+1) hmax μ htZ
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hm₂ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hm₂ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr₁, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr₁] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr₁] <;> omega)
      on_goal -1 => (rintro r₂ ν₂ ⟨hr₂,hν₂⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₂
  have hm₃ := LightSourceControlsMax.meets (d := d+1) hmax μ hsZ
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hm₃ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hm₃ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr₂, scratch, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr₂, scratch] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr₂, scratch] <;> omega)
      on_goal -1 => (rintro r₃ ν₃ ⟨hr₃,hν₃⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₃
  have hr₃' : r₃=(scratch J W logP logE : ℤ) := hr₃
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (stride W K : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stride, ]; first | omega | (ring_nf; omega)) | omega | (simp [stride] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, stride] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (span J W K S logP logE : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, span, hr₃', ]; first | omega | (ring_nf; omega)) | omega | (simp [span, hr₃'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, span, hr₃'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,rfl⟩

def program : Program := [body 1,LightSourceControlsMax.body]

end ThreeSum.LightSourceControlsSpan
end


