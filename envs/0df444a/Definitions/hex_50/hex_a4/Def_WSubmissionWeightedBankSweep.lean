-- Prove2me | Definitions.hex_50.hex_a4.Def_WSubmissionWeightedBankSweep
-- name    : WSubmissionWeightedBankSweep
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:18:45.772199+00:00
-- url     : https://prove2.me/theorems/50a4abf0-c5f3-5584-86db-0dfae5bd86ea
-- title:
--   W module Submission.Weighted.BankSweep
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_da.hex_b7.Def_WSubmissionWeightedBankCoordinate
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_a4.hex_4a.Def_WSubmissionWeightedBankStageModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Actual ascending coordinate sweep, retaining every compact bank stage. -/
namespace ThreeSum.LightWeightedBankSweep
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 5000000
variable {lim : Limits} {P : Program}

def roundBody (pCoord : ℕ) : Stmt :=
  .call pCoord [v 0,k 2 *' (v 0 -' (v 7 +' k 1)),k 2 *' (v 0 -' (v 7 +' k 1)) +' k 1,
    v 1,v 2,v 3,v 4,v 5,v 6 +' v 7 *' v 2,v 6 +' (v 7 +' k 1) *' v 2] 8

def body (pCoord : ℕ) : Stmt := .for 7 (v 0) (roundBody pCoord)

def time (N L n : ℕ) : ℕ :=N*(LightWeightedBankCoordinate.time N L n+100)+100

def Preserved (μ μ' : ℕ→ℤ) (keyBase n base N : ℕ) : Prop :=
  ∀ x, (x<keyBase ∨ keyBase+4*n≤x) → (x<base+n ∨ base+(N+1)*n≤x) → μ' x=μ x

def Stages {N T n : ℕ} (E : Enumeration N T n) (φ : ℕ→TritWord N→ℤ)
    (base : ℕ) (k : ℕ) (μ : ℕ→ℤ) : Prop :=
  ∀ s≤k, ∀ j<n, μ (base+s*n+j)=φ s (E.word j)

def Inv {N T n : ℕ} (E : Enumeration N T n) (φ : ℕ→TritWord N→ℤ)
    (μ : ℕ→ℤ) (a powers L keyBase base : ℕ) (k : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ→ℤ), σ=⟨frame [N,a,n,powers,L,keyBase,base,k,r],μ'⟩ ∧
    Stages E φ base k μ' ∧ Preserved μ μ' keyBase n base N ∧
    Powers μ' powers (2*N)

/-- Generic loop rule; its coordinate premise is instantiated by the real
metadata/pass routine in the concrete zeta and inverse sweep theorems. -/
theorem meets_core {N T n pMain pCoord a powers L keyBase base d : ℕ}
    (hmain : P[pMain]?=some (body pCoord))
    (E : Enumeration N T n) (φ : ℕ→TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hmeta : keyBase+4*n≤powers)
    (hpows : powers+(2*N+1)≤base) (hspace : base+(N+1)*n≤lim.space)
    (hNword : 2*(N : ℤ)+3≤lim.word) (hL : L≤2*N)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsource : ∀ j<n, μ (base+j)=φ 0 (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hd : d+1≤lim.depth)
    (hcoord : ∀ k (hk : k<N), ∀ μ' : ℕ→ℤ,
      (∀ j<n, μ' (a+j)=(address (E.word j) : ℤ)) → Powers μ' powers (2*N) →
      (∀ j<n, μ' (base+k*n+j)=φ k (E.word j)) →
      Meets lim P pCoord (d+1)
        [N,low (⟨k,hk⟩ : Fin N),high (⟨k,hk⟩ : Fin N),a,n,powers,L,keyBase,
          base+k*n,base+(k+1)*n] μ' (LightWeightedBankCoordinate.time N L n)
        (fun _ μ'' => (∀ j<n, μ'' (base+(k+1)*n+j)=φ (k+1) (E.word j)) ∧
          LightWeightedBankCoordinate.Preserved μ' μ'' keyBase n (base+(k+1)*n))) :
    Meets lim P pMain d [N,a,n,powers,L,keyBase,base] μ (time N L n)
      (fun _ μ' => Stages E φ base N μ' ∧ Preserved μ μ' keyBase n base N ∧ Powers μ' powers (2*N)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv E φ μ a powers L keyBase base) N
    (LightWeightedBankCoordinate.time N L n+80) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,?_,?_,hpowers⟩
    · simp only [update_frame_setLocal]
      congr 1
      simp only [setLocal, List.length_cons, List.length_nil, List.set_cons_succ, List.set_nil, List.replicate_zero, List.append_nil]
      change frame [(N : ℤ),a,n,powers,L,keyBase,base,0]=
        frame ([(N : ℤ),a,n,powers,L,keyBase,base,0]++[0])
      exact (frame_append_zeros _ 1).symm
    · intro s hs j hj
      have hz : s=0 := by omega
      subst s
      simpa using hsource j hj
    · intro x _ _
      rfl
  case round =>
    rintro k _ hk _ ⟨r,μ',rfl,hstages,hkeep,hp⟩
    have hcm : ∀ j<n, μ' (a+j)=(address (E.word j) : ℤ) := by
      intro j hj
      exact (hkeep _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hcodes j hj)
    have hc := hcoord k hk μ' hcm hp (hstages k le_rfl)
    have hlow := low_step hk
    have hhigh := high_step hk
    have hsub : (N : ℤ)-((k : ℤ)+1)=((N-(k+1) : ℕ) : ℤ) := by omega
    have hnext : base+(k+1)*n+n≤base+(N+1)*n := by
      have hm := Nat.mul_le_mul_right n (show k+2≤N+1 by omega)
      rw [Nat.add_mul] at hm
      nlinarith
    have hsrcWord : ((base+k*n : ℕ) : ℤ)≤lim.word := by
      have hm := Nat.mul_le_mul_right n (show k≤N+1 by omega)
      exact (Int.ofNat_le.mpr (show base+k*n≤lim.space by omega)).trans hw
    have hdstWord : ((base+(k+1)*n : ℕ) : ℤ)≤lim.word := by
      have hm := Nat.mul_le_mul_right n (show k+1≤N+1 by omega)
      exact (Int.ofNat_le.mpr (show base+(k+1)*n≤lim.space by omega)).trans hw
    have hmulWord : (k : ℤ)*(n : ℤ)≤lim.word := by
      have hm := Nat.mul_le_mul_right n (show k≤N+1 by omega)
      exact (by exact_mod_cast (show k*n≤lim.space by omega) : (k : ℤ)*(n : ℤ)≤(lim.space : ℤ)).trans hw
    have hmulNextWord : ((k : ℤ)+1)*(n : ℤ)≤lim.word := by
      have hm := Nat.mul_le_mul_right n (show k+1≤N+1 by omega)
      exact (by exact_mod_cast (show (k+1)*n≤lim.space by omega) : ((k : ℤ)+1)*(n : ℤ)≤(lim.space : ℤ)).trans hw
    have hdstWord' : (base : ℤ)+((k : ℤ)+1)*(n : ℤ)≤lim.word := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hdstWord
    have hmulNextNonneg : 0≤((k : ℤ)+1)*(n : ℤ) := mul_nonneg (by omega) (by omega)
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlow,hhigh,hsub,LightWeightedBankCoordinate.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hlow,hhigh,hsub,LightWeightedBankCoordinate.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hlow,hhigh,hsub,LightWeightedBankCoordinate.time] <;> omega)
      on_goal -1 => (rintro out μ'' ⟨hout,hcoordKeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,out,μ'',?_,?_,?_,?_⟩
    · simp [Inv,update_frame_setLocal]
    · intro s hs j hj
      by_cases he : s=k+1
      · subst s
        exact hout j hj
      · have hsk : s≤k := by omega
        have hm := Nat.mul_le_mul_right n hsk
        have hpres := hcoordKeep (base+s*n+j) (Or.inr (by omega)) (Or.inl (by
          rw [Nat.succ_mul]
          omega))
        exact hpres.trans (hstages s hsk j hj)
    · intro x hxMeta hxStages
      have hxOut : x<base+(k+1)*n ∨ base+(k+1)*n+n≤x := by
        rcases hxStages with hx|hx
        · left
          rw [Nat.succ_mul]
          omega
        · right
          omega
      exact (hcoordKeep x hxMeta hxOut).trans (hkeep x hxMeta hxStages)
    · intro j hj
      exact (hcoordKeep (powers+j) (Or.inr (by omega)) (Or.inl (by
        rw [Nat.succ_mul]
        omega))).trans (hp j hj)
  case done =>
    rintro _ _ ⟨r,μ',rfl,hstages,hkeep,hp⟩
    exact ⟨hstages,hkeep,hp⟩
  case bound =>
    rintro k _ hk _ ⟨r,μ',rfl,hstages,hkeep,hp⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightWeightedBankSweep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


