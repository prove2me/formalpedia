-- Prove2me | Definitions.hex_8c.hex_c9.Def_WSubmissionThreeSumLightPrimeAddArray
-- name    : WSubmissionThreeSumLightPrimeAddArray
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:16:05.217099+00:00
-- url     : https://prove2.me/theorems/8cc90152-db9a-5dcc-9d63-9a003111f6d1
-- title:
--   W module Submission.ThreeSum.LightPrimeAddArray
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_88.hex_7c.Def_WSubmissionThreeSumLightPrimeCoefficient
import Definitions.hex_62.hex_23.Def_WSubmissionThreeSumLightCoefficientDecode
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightPrimeAddArray
open Light
set_option maxHeartbeats 2000000

def body (pMulAdd : ℕ) : Stmt :=
  .for 5 (v 3) (
    .call pMulAdd [M (v 0 +' v 5),k 1,M (v 1 +' v 5),v 4] 6 ;;
    .store (v 2 +' v 5) (v 6))

def time (n p : ℕ) : ℕ := n*(LightPrimeCoefficient.mulAddTime p+60)+10

def Inv (μ : ℕ → ℤ) (srcA srcB dst n p : ℕ) (f g : ℕ → ℕ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ), σ=⟨frame [srcA,srcB,dst,n,p,i,r],ν⟩ ∧
    (∀ j < i, ν (dst+j)=(((f j+g j)%p : ℕ) : ℤ)) ∧ SameOutside μ ν dst n

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc pMulAdd pDivide srcA srcB dst n p : ℕ}
    (hp : P[proc]?=some (body pMulAdd))
    (hadd : P[pMulAdd]?=some (LightPrimeCoefficient.mulAddBody pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : depth+1<lim.depth) (hpp : 1<p)
    (hA : srcA+n≤dst) (hB : srcB+n≤dst) (hD : dst+n≤lim.space)
    (hreadA : ∀ i<n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i<n, μ (srcB+i)=(g i : ℤ))
    (hf : ∀ i<n, f i<p) (hg : ∀ i<n, g i<p)
    (hword : (LightPrimeCoefficient.word p : ℤ)≤lim.word) :
    Meets lim P proc depth [srcA,srcB,dst,n,p] μ (time n p)
      (fun _ ν => (∀ i<n, ν (dst+i)=(((f i+g i)%p : ℕ) : ℤ)) ∧ SameOutside μ ν dst n) := by
  have hpWord : (p : ℤ)≤lim.word := by
    have hh : p≤LightPrimeCoefficient.word p := by unfold LightPrimeCoefficient.word; nlinarith
    exact (Int.ofNat_le.mpr hh).trans hword
  have h1 : (1 : ℤ)≤lim.word := by omega
  apply Meets.of_body hp
  unfold body time
  refine Ends.for (Inv μ srcA srcB dst n p f g) n
    (LightPrimeCoefficient.mulAddTime p+50) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
  case round =>
    rintro j _ hj _ ⟨old,ν,rfl,written,kept⟩
    have hrA : ν (srcA+j)=(f j : ℤ) := (kept _ (Or.inl (by omega))).trans (hreadA j hj)
    have hrB : ν (srcB+j)=(g j : ℤ) := (kept _ (Or.inl (by omega))).trans (hreadB j hj)
    have hf' := hf j hj
    have hg' := hg j hj
    have hfw : (f j : ℤ)≤lim.word := (by exact_mod_cast (Nat.le_of_lt hf') : (f j : ℤ)≤(p : ℤ)).trans hpWord
    have hgw : (g j : ℤ)≤lim.word := (by exact_mod_cast (Nat.le_of_lt hg') : (g j : ℤ)≤(p : ℤ)).trans hpWord
    have hresWord : (((f j+g j)%p : ℕ) : ℤ)≤lim.word :=
      (by exact_mod_cast Nat.le_of_lt (Nat.mod_lt _ (by omega : 0<p)) : (((f j+g j)%p : ℕ) : ℤ)≤(p : ℤ)).trans hpWord
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (LightPrimeCoefficient.mulAdd_meets (d := depth+1) (acc := f j) (x := 1) (y := g j) (p := p) hadd hdivide ν (by omega) (by omega) hf' hpp hg' hword _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightPrimeCoefficient.mulAdd_meets (d := depth+1) (acc := f j) (x := 1) (y := g j) (p := p) hadd hdivide ν (by omega) (by omega) hf' hpp hg' hword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrA,hrB,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hrA,hrB,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hrA,hrB,LightPrimeCoefficient.mulAddTime] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hν₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst ν₁
    have hr : result=(((f j+g j)%p : ℕ) : ℤ) := by simpa using hresult
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+j) ((f j+g j)%p : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hr,LightPrimeCoefficient.mulAddTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,result,Function.update ν (dst+j) (((f j+g j)%p : ℕ) : ℤ),
      by simp [update_frame_setLocal],?_,kept.update ⟨by omega,by omega⟩ _⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_of_ne (by omega)]
      exact written i hi
    · simp
  case done => rintro _ _ ⟨r,ν,rfl,written,kept⟩; exact ⟨written,kept⟩
  case bound => rintro j _ _ _ ⟨r,ν,rfl,_,_⟩; (focus
                                                try have := Std.space_le (by assumption)
                                                try have := Std.const_le (by assumption)
                                                simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightPrimeAddArray
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


