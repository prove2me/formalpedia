-- Prove2me | Definitions.hex_34.hex_e9.Def_ThreeSumFull23fix4h1
-- name    : ThreeSumFull23fix4h1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:11:39.399409+00:00
-- url     : https://prove2.me/theorems/34e93c3b-9c17-5e5c-83a5-6872bfc9be90
-- title:
--   ThreeSumFull23fix4h1
-- statement:
--   ThreeSumFull23fix4h1 is the next chunk after ThreeSumFull23fix4g3 in the three-sum development. Its sole first import is the published SERVER module Definitions.Def_ThreeSumFull23fix4g3 (PUBLISHED run527 3rd poll, job cc3933ec-8de7-4ce2-a9e1-9367d8f114a8, theorem_id f2a60a2a-f565-5114-9e62-74ab3a0ede61, server sha 1267ad8e73a0a2bb3da0ef4bcf68507578ba54deaf2142ad8d166e3ef258c7cb recomputed from poll definitions field; server name ThreeSumFull23fix4g3 == staged L1 exactly, no fresh-restage/repoint needed). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/notation/local-notation absent; sole keeper hb2000000 removed-first at staging, no 1800000 fallback invoked, nothing raised). gate527 own-olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4h1 WALL 8.44s <=180s peakRSS 7192292KiB pinned v4.33.1 shared-cache threesum sandbox (wave6/threesum/sandbox; sandbox byte-identical asserted; sandbox-clear 0s bounded cwd-scoped /proc exe-filtered, only own-module oleans deleted), FULL64 recomputed fresh == metadata handoffs/three-sum-23fix4h-successor/metadata.json (eb77cf2bb5fa85159a271e3a580d0df7cf2a79060867f20454135eda3fcff724).

import Definitions.hex_f2.hex_a6.Def_ThreeSumFull23fix4g3

import Mathlib
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightExtensionSeedRow (from Submission/Submission/ThreeSum/LightExtensionSeedRow.lean) -/

namespace ThreeSum.LightExtensionSeedRow
open Light

def trajectory (mul : ℕ → ℕ → ℕ) (x y : ℕ) : ℕ → ℕ
  | 0 => y
  | i+1 => mul (trajectory mul x y i) x

theorem trajectory_lt (mul : ℕ → ℕ → ℕ) {q x y : ℕ}
    (hx : x< q) (hy : y< q) (hm : ∀ a < q, ∀ b < q, mul a b< q) (i : ℕ) :
    trajectory mul x y i< q := by
  induction i with
  | zero => exact hy
  | succ i hi => exact hm _ hi x hx

def roundBody (pDigit : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDigit [v 7,k 1,v 2] 9 ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( v 8))) (v 9) ) (
  .set 7 (M ((Expr.op Op.add (Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 7 ) ( v 1)) )) ( v 3))))
)))

def body (pDigit : ℕ) : Stmt :=
  (Stmt.seq (
  .set 7 (v 4) ) (Stmt.seq ( .for 8 (v 6) (roundBody pDigit) ) ( .set 0 (v 7)
)))

def time (len q : ℕ) : ℕ := len*(LightRadixDigit.time q+100)+30

def word (len q p : ℕ) : ℕ := 10*(q*q+q+p+len+10)

def Inv (μ : ℕ → ℤ) (table q p x y dst len : ℕ) (mul : ℕ → ℕ → ℕ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ (old : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [table,q,p,x,y,dst,len,trajectory mul x y i,i,old],ν⟩ ∧
    (∀ j < i, ν (dst+j)=(((trajectory mul x y j)%p : ℕ) : ℤ)) ∧ SameOutside μ ν dst len

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc pDigit pDivide table q p x y dst len : ℕ}
    (hp : P[proc]?=some (body pDigit))
    (hdigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (mul : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+1< lim.depth)
    (hx : x< q) (hy : y< q) (hmod : 0< p)
    (htable : table+q*q≤ dst) (hspace : dst+len≤ lim.space)
    (hread : ∀ a < q, ∀ b < q, μ (table+a*q+b)=(mul a b : ℤ))
    (hmul : ∀ a < q, ∀ b < q, mul a b< q)
    (hword : (word len q p : ℤ)≤ lim.word) :
    Meets lim P proc depth [table,q,p,x,y,dst,len] μ (time len q)
      (fun z ν => z=(trajectory mul x y len : ℤ) ∧
        (∀ i < len, ν (dst+i)=(((trajectory mul x y i)%p : ℕ) : ℤ)) ∧ SameOutside μ ν dst len) := by
  have hb (z : ℕ) (hz : z≤ word len q p) : (z : ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hqWord := hb q (by unfold word; omega)
  have hpWord := hb p (by unfold word; omega)
  have hyWord := hb y (by unfold word; omega)
  have hxWord := hb x (by unfold word; omega)
  have h1 : (1 : ℤ)≤ lim.word := by unfold word at hword; omega
  have hrun (i : ℕ) : trajectory mul x y i< q := trajectory_lt mul hx hy hmul i
  have hrunWord (i : ℕ) : (trajectory mul x y i : ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_of_lt (hrun i))).trans hqWord
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (y : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := len*(LightRadixDigit.time q+100)+6)
    (Q := Inv μ table q p x y dst len mul len)
    (Inv μ table q p x y dst len mul) len (LightRadixDigit.time q+90)
    ?start ?round ?done ?bound) ?finish
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · simp only [trajectory]
      exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro i hi; omega
  case round =>
    rintro i _ hi _ ⟨old,ν,rfl,written,kept⟩
    have hz := hrun i
    have hzWord := hrunWord i
    have hnext := hrunWord (i+1)
    have hm : trajectory mul x y i*q+x< q*q := by nlinarith
    have hprod : trajectory mul x y i*q≤ q*q := by nlinarith
    have hprodWord := hb (trajectory mul x y i*q) (by unfold word; omega)
    have hread' : ν (table+trajectory mul x y i*q+x)=(trajectory mul x y (i+1) : ℤ) := by
      rw [kept _ (Or.inl (by omega)),hread _ hz x hx]
      rfl
    have hcallWord : (LightRadixDigit.word (trajectory mul x y i) 1 p : ℤ)≤ lim.word := by
      apply hb
      unfold LightRadixDigit.word word
      omega
    have htime : LightRadixDigit.time (trajectory mul x y i)≤ LightRadixDigit.time q := by
      unfold LightRadixDigit.time
      omega
    have hrem := Nat.mod_lt (trajectory mul x y i) hmod
    have hremWord := (Int.ofNat_le.mpr (Nat.le_of_lt hrem)).trans hpWord
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightRadixDigit.meets (d := depth+1) (k := trajectory mul x y i) (b := 1) (p := p) hdigit hdivide ν (by omega) hcallWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightRadixDigit.meets (d := depth+1) (k := trajectory mul x y i) (b := 1) (p := p) hdigit hdivide ν (by omega) hcallWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro val ν₁ ⟨hval,hν₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν₁
    have hv : val=(((trajectory mul x y i)%p : ℕ) : ℤ) := by simpa using hval
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) ((trajectory mul x y i)%p : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hv, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hv, LightRadixDigit.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have haddr : ((table : ℤ)+(trajectory mul x y i : ℤ)*(q : ℤ)+(x : ℤ)).toNat=
        table+trajectory mul x y i*q+x := by norm_cast
    have hread'' (value : ℤ) : Function.update ν (dst+i) value
        (table+trajectory mul x y i*q+x)=(trajectory mul x y (i+1) : ℤ) := by
      rw [Function.update_of_ne (by omega),hread']
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (trajectory mul x y (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr, hread'', LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [haddr, hread'', LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddr, hread'', LightRadixDigit.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,val,Function.update ν (dst+i) (((trajectory mul x y i)%p : ℕ) : ℤ),
      by simp [update_frame_setLocal],?_,kept.update ⟨by omega,by omega⟩ _⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact written j hj
    · simp
  case done => rintro _ _ h; exact h
  case bound => rintro i _ _ _ ⟨old,ν,rfl,_,_⟩; ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    rintro _ ⟨old,ν,rfl,written,kept⟩
    have hz := hrunWord len
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (trajectory mul x y len : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,written,kept⟩

def program : Program := [body 1,LightRadixDigit.body 2,LightSmallDivide.body]

end ThreeSum.LightExtensionSeedRow
end


