-- Prove2me | Definitions.hex_1c.hex_e2.Def_WSubmissionThreeSumLightSpanAxpy
-- name    : WSubmissionThreeSumLightSpanAxpy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:53:36.655392+00:00
-- url     : https://prove2.me/theorems/1ce29bff-34a2-5b43-a619-60fb238d9809
-- title:
--   W module Submission.ThreeSum.LightSpanAxpy
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_88.hex_7c.Def_WSubmissionThreeSumLightPrimeCoefficient
import Definitions.hex_4f.hex_54.Def_WSubmissionThreeSumLightTernaryPass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual vector axpy over stored prime-field representatives. -/
namespace ThreeSum.LightSpanAxpy
open Light
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def roundBody (pMulAdd : ℕ) : Stmt :=
  .set 7 (M (v 0 +' v 6)) ;;
  .set 8 (M (v 1 +' v 6)) ;;
  .call pMulAdd [v 7,v 4,v 8,v 5] 9 ;;
  .store (v 2 +' v 6) (v 9)

def body (pMulAdd : ℕ) : Stmt := .for 6 (v 3) (roundBody pMulAdd)
def time (J p : ℕ) : ℕ := J*(LightPrimeCoefficient.mulAddTime p+150)+20

def values (f row : ℕ → ℕ) (a p i : ℕ) : ℤ := ((f i+a*row i)%p : ℕ)

def Inv (μ : ℕ → ℤ) (src rowBase dst J a p : ℕ) (f row : ℕ → ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ x y z : ℤ, σ=⟨frame [src,rowBase,dst,J,a,p,j,x,y,z],wrote μ dst (values f row a p) j⟩

variable {lim : Limits} {P : Program}

theorem meets {pMain pMulAdd pDivide src rowBase dst J a p d : ℕ}
    (hmain : P[pMain]?=some (body pMulAdd))
    (hmul : P[pMulAdd]?=some (LightPrimeCoefficient.mulAddBody pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f row : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word) (hsrc : src+J≤dst) (hrow : rowBase+J≤dst)
    (hdst : dst+J≤lim.space) (hp : 0<p) (ha : a<p)
    (hword : (LightPrimeCoefficient.word p : ℤ)≤lim.word)
    (hf : ∀ i<J, f i<p) (hr : ∀ i<J, row i<p)
    (hread : ∀ i<J, μ (src+i)=(f i : ℤ))
    (hreadRow : ∀ i<J, μ (rowBase+i)=(row i : ℤ))
    (hd : d+2≤lim.depth) :
    Meets lim P pMain d [src,rowBase,dst,J,a,p] μ (time J p)
      (fun _ ν => (∀ i<J, ν (dst+i)=values f row a p i) ∧ SameOutside μ ν dst J) := by
  have hsmall (x : ℕ) (hx : x<p) : (x : ℤ)≤lim.word := by
    have hh : x≤LightPrimeCoefficient.word p := by unfold LightPrimeCoefficient.word; nlinarith
    exact (Int.ofNat_le.mpr hh).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ src rowBase dst J a p f row) J (LightPrimeCoefficient.mulAddTime p+120)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,?_⟩
    simp [Inv,update_frame_setLocal,wrote_zero]
    change frame [(src : ℤ),rowBase,dst,J,a,p,0]=
      frame ([(src : ℤ),rowBase,dst,J,a,p,0]++[0,0,0])
    exact (frame_append_zeros _ 3).symm
  case round =>
    rintro i _ hi _ ⟨x,y,z,rfl⟩
    let ν := wrote μ dst (values f row a p) i
    have hRead : ν (src+i)=(f i : ℤ) := by dsimp only [ν]; rw [wrote_rest (Or.inl (by omega)),hread i hi]
    have hRowRead : ν (rowBase+i)=(row i : ℤ) := by dsimp only [ν]; rw [wrote_rest (Or.inl (by omega)),hreadRow i hi]
    have hF := hsmall (f i) (hf i hi)
    have hR := hsmall (row i) (hr i hi)
    have hMod := hsmall ((f i+a*row i)%p) (Nat.mod_lt _ hp)
    have hc := LightPrimeCoefficient.mulAdd_meets (d := d+1) hmul hdivide ν (by omega) hp (hf i hi) ha (hr i hi) hword
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (f i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ν,hRead,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [ν,hRead,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, ν,hRead,LightPrimeCoefficient.mulAddTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (row i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ν,hRowRead,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [ν,hRowRead,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, ν,hRowRead,LightPrimeCoefficient.mulAddTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ν,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [ν,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, ν,LightPrimeCoefficient.mulAddTime] <;> omega)
      on_goal -1 => (rintro out ξ ⟨hout,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst ξ
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+i) (values f row a p i) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout,values,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hout,values,LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hout,values,LightPrimeCoefficient.mulAddTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(f i : ℤ),(row i : ℤ),out,?_⟩
    simp [Inv,ν,update_frame_setLocal,wrote_succ]
  case done =>
    rintro _ _ ⟨x,y,z,rfl⟩
    exact ⟨fun i hi => wrote_done hi,fun x hx => wrote_rest hx⟩
  case bound =>
    rintro i _ hi _ ⟨x,y,z,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightSpanAxpy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


