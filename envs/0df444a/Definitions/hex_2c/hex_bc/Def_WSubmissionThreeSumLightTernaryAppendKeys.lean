-- Prove2me | Definitions.hex_2c.hex_bc.Def_WSubmissionThreeSumLightTernaryAppendKeys
-- name    : WSubmissionThreeSumLightTernaryAppendKeys
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:17:30.701586+00:00
-- url     : https://prove2.me/theorems/2cbcf44f-9734-5fb2-b37a-1511ba3acbf4
-- title:
--   W module Submission.ThreeSum.LightTernaryAppendKeys
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a2.hex_78.Def_WSubmissionThreeSumLightSignedRowHash
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryAppendKeys
open Light
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def body (pHash : ℕ) : Stmt :=
  .for 9 (v 4) (
    .call pHash [v 0 +' v 9 *' v 5,v 1,v 8,v 5,v 6] 10 ;;
    .store (v 3 +' v 9) (M (v 2 +' v 9) +' v 7 *' v 10))

def key (p power len : ℕ) (old : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  old i+power*(LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len%p)

def time (n len p b : ℕ) : ℕ := n*(LightSignedRowHash.time len p b+120)+30
def word (len p b power : ℕ) : ℕ := LightSignedRowHash.word len p b+power*p+100

structure Procs (P : Program) (main : ℕ) where
  hash : ℕ
  mainBody : P[main]?=some (body hash)
  hashProcs : LightSignedRowHash.Procs P hash

def Inv (μ : ℕ → ℤ) (matrix row oldBase dst n len p power scratch : ℕ)
    (old : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (val : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [matrix,row,oldBase,dst,n,len,p,power,scratch,i,val],ν⟩ ∧
    (∀ j<i, ν (dst+j)=(key p power len old z c j : ℤ)) ∧ Kept μ ν dst

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem Procs.meets {main matrix row oldBase dst n len p power scratch b : ℕ}
    (S : Procs P main) (μ : ℕ → ℤ) (old : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (c : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : depth+3<lim.depth) (hbp : b<p)
    (hmatrix : matrix+n*len≤dst) (hrow : row+len≤dst) (hold : oldBase+n≤dst)
    (hout : dst+n≤scratch) (hspace : scratch+len≤lim.space)
    (hmRead : ∀ i<n, ∀ k<len, μ (matrix+i*len+k)=z i k)
    (hcRead : ∀ k<len, μ (row+k)=(c k : ℤ))
    (hoRead : ∀ i<n, μ (oldBase+i)=(old i : ℤ))
    (hzBound : ∀ i<n, ∀ k<len, |z i k|≤(b : ℤ))
    (hcBound : ∀ k<len, c k≤p) (hoBound : ∀ i<n, old i<power)
    (hword : (word len p b power : ℤ)≤lim.word) :
    Meets lim P main depth [matrix,row,oldBase,dst,n,len,p,power,scratch] μ (time n len p b)
      (fun _ ν => (∀ i<n, ν (dst+i)=(key p power len old z c i : ℤ)) ∧ Kept μ ν dst) := by
  have hp : 0<p := by omega
  have hwHash : (LightSignedRowHash.word len p b : ℤ)≤lim.word := by unfold word at hword; omega
  have hpowerWord : (power : ℤ)≤lim.word := by
    have hh : power≤power*p := Nat.le_mul_of_pos_right _ hp
    unfold word at hword
    omega
  have hpowerPWord : ((power*p : ℕ) : ℤ)≤lim.word := by unfold word at hword; omega
  have hnWord : (n : ℤ)≤lim.word := by omega
  have hkeyBound (i : ℕ) (hi : i<n) : key p power len old z c i<power*p := by
    have hh := Nat.mod_lt (LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len) hp
    have ho := hoBound i hi
    unfold key
    nlinarith
  have hkeyWord (i : ℕ) (hi : i<n) : ((key p power len old z c i : ℕ) : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (hkeyBound i hi).le).trans hpowerPWord
  apply Meets.of_body S.mainBody
  unfold body time
  refine Ends.for (Inv μ matrix row oldBase dst n len p power scratch old z c) n
    (LightSignedRowHash.time len p b+110) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,?_,SameOn.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro i hi; omega
  case round =>
    rintro i _ hi _ ⟨val,ν,rfl,written,kept⟩
    have hprod : i*len+len≤n*len := by nlinarith
    have hmatrixEnd : matrix+i*len+len≤scratch := by omega
    have hmValues (k : ℕ) (hk : k<len) : ν (matrix+i*len+k)=z i k :=
      (kept _ (by omega)).trans (hmRead i hi k hk)
    have hcValues (k : ℕ) (hk : k<len) : ν (row+k)=(c k : ℤ) :=
      (kept _ (by omega)).trans (hcRead k hk)
    have hoValues : ν (oldBase+i)=(old i : ℤ) :=
      (kept _ (by omega)).trans (hoRead i hi)
    have hrowEnd : row+len≤scratch := by omega
    have hrowWord : ((i*len : ℕ) : ℤ)≤lim.word := by omega
    unfold key at hkeyWord
    unfold body at *
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (S.hashProcs.meets (depth := depth+1) ν (z i) c hw (by omega) hbp hmatrixEnd hrowEnd hspace hmValues hcValues (hzBound i hi) hcBound hwHash _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (S.hashProcs.meets (depth := depth+1) ν (z i) c hw (by omega) hbp hmatrixEnd hrowEnd hspace hmValues hcValues (hzBound i hi) hcBound hwHash) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedRowHash.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSignedRowHash.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightSignedRowHash.time] <;> omega)
      on_goal -1 => (rintro r ξ ⟨hr,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hoNew : ξ (oldBase+i)=(old i : ℤ) := (hkeep _ (Or.inl (by omega))).trans hoValues
    have haddr : ((oldBase : ℤ)+(i : ℤ)).toNat=oldBase+i := by omega
    have hoWord : (old i : ℤ)≤lim.word := by have hh := hoBound i hi; omega
    have hhashBound := Nat.mod_lt (LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len) hp
    have hhashWord : (((LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len)%p : ℕ) : ℤ)≤lim.word := by
      have hpWord : (p : ℤ)≤lim.word := by unfold LightSignedRowHash.word at hwHash; omega
      omega
    have hmulWord : ((power*(LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len%p) : ℕ) : ℤ)≤lim.word := by
      have hh := hkeyWord i hi
      omega
    have hmodcast : ((LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len : ℕ) : ℤ)%(p : ℤ)=
        ((LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len%p : ℕ) : ℤ) := by norm_cast
    have hmulNonneg : 0≤(power : ℤ)*(((LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len%p : ℕ) : ℤ)) := by positivity
    have hprodIntNonneg : 0≤(power : ℤ)*(((LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len : ℕ) : ℤ)%(p : ℤ)) := by rw [hmodcast]; positivity
    have hprodIntWord : (power : ℤ)*(((LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len : ℕ) : ℤ)%(p : ℤ))≤lim.word := by
      rw [hmodcast]
      exact_mod_cast hmulWord
    have hoMemNonneg : 0≤ξ (oldBase+i) := by rw [hoNew]; positivity
    have hsumMemWord : ξ (oldBase+i)+(power : ℤ)*(((LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len : ℕ) : ℤ)%(p : ℤ))≤lim.word := by
      rw [hoNew,hmodcast]
      exact_mod_cast hkeyWord i hi
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+i) (key p power len old z c i) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, key,hr,hoNew,haddr,frame,LightSignedRowHash.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [key,hr,hoNew,haddr,frame,LightSignedRowHash.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, key,hr,hoNew,haddr,frame,LightSignedRowHash.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp [frame],r,Function.update ξ (dst+i) (key p power len old z c i : ℤ),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega),hkeep _ (Or.inl (by omega))]
        exact written j hj
      · simp
    · intro j hj
      rw [Function.update_of_ne (by omega),hkeep _ (Or.inl (by omega)),kept _ hj]
  case done => rintro _ _ ⟨val,ν,rfl,written,kept⟩; exact ⟨written,kept⟩
  case bound => rintro i _ _ _ ⟨val,ν,rfl,_,_⟩; (focus
                                                  try have := Std.space_le (by assumption)
                                                  try have := Std.const_le (by assumption)
                                                  simp [Limits.Addr, abs_le, -abs_mul] <;> omega)


def program : Program := LightSignedRowHash.program++[body 0]

def procs : Procs program 6 where
  hash := 0
  mainBody := rfl
  hashProcs := {
    lift := 1,dot := 2,rawDot := 3,digit := 4,divide := 5,
    mainBody := rfl,liftBody := rfl,dotBody := rfl,rawBody := rfl,
    digitBody := rfl,divideBody := rfl }

theorem key_lt (p power len : ℕ) (old : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (i : ℕ)
    (hp : 0<p) (ho : old i<power) : key p power len old z c i<power*p := by
  have hm := Nat.mod_lt (LightNaturalDot.dot c (fun k => LightSignedRowHash.lifted p (z i k)) len) hp
  unfold key
  nlinarith

end ThreeSum.LightTernaryAppendKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


