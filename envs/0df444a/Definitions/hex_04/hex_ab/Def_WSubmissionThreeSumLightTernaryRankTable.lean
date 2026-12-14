-- Prove2me | Definitions.hex_04.hex_ab.Def_WSubmissionThreeSumLightTernaryRankTable
-- name    : WSubmissionThreeSumLightTernaryRankTable
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:24:18.382387+00:00
-- url     : https://prove2.me/theorems/04ab33eb-936d-5c87-9dea-81a1c55f7781
-- title:
--   W module Submission.ThreeSum.LightTernaryRankTable
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_74.hex_72.Def_WSubmissionThreeSumLightTernaryRank
import Definitions.hex_4f.hex_54.Def_WSubmissionThreeSumLightTernaryPass
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual rank-table construction over a compressed ternary code segment. -/

namespace ThreeSum.LightTernaryRankTable

open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType
  ThreeSum.TernaryBank ThreeSum.TernaryCodeSemantics

set_option maxHeartbeats 2000000

variable {lim : Limits} {P : Program}

def roundBody (pRank : ℕ) : Stmt :=
  .set 6 (M (v 1 +' v 5)) ;;
  .call pRank [v 0,v 6,v 3] 7 ;;
  .store (v 4 +' v 5) (v 7)

/-- Arguments: number of trits, compact code base, count, powers base, rank destination. -/
def body (pRank : ℕ) : Stmt := .for 5 (v 2) (roundBody pRank)

def time (N n : ℕ) : ℕ := n*(LightTernaryRank.time N+100)+20

def values (N : ℕ) (codes : ℕ → ℕ) (j : ℕ) : ℤ :=
  LightTernaryRank.partialRank N (codes j) N

def Inv (μ : ℕ → ℤ) (N a n powers dst : ℕ) (codes : ℕ → ℕ)
    (j : ℕ) (σ : State) : Prop :=
  ∃ code result : ℤ, σ=⟨frame [N,a,n,powers,dst,j,code,result],
    wrote μ dst (values N codes) j⟩

theorem meets {pMain pRank pDigit pErase N a n powers dst d : ℕ}
    (hmain : P[pMain]?=some (body pRank))
    (hrank : P[pRank]?=some (LightTernaryRank.body pDigit))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (codes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ dst) (hp : powers+(2*N+1) ≤ dst)
    (hdst : dst+n ≤ lim.space)
    (hword : ((2^(2*N+1) : ℕ) : ℤ) ≤ lim.word)
    (hscalar : ((2*N+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (a+j)=(codes j : ℤ))
    (hpowers : Powers μ powers (2*N))
    (hcodes : ∀ j < n, codes j < 2^(2*N))
    (hdepth : d+2*N+3 ≤ lim.depth) :
    Meets lim P pMain d [N,a,n,powers,dst] μ (time N n)
      (fun _ ν => (∀ j < n, ν (dst+j)=values N codes j) ∧
        SameOutside μ ν dst n) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ N a n powers dst codes) n
    (LightTernaryRank.time N+85) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,?_⟩
    simp [Inv,update_frame_setLocal,wrote_zero]
    change frame [(N : ℤ),a,n,powers,dst,0]=
      frame ([(N : ℤ),a,n,powers,dst,0] ++ [0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro j _ hj _ ⟨code,result,rfl⟩
    let μj := wrote μ dst (values N codes) j
    have hkeep : ∀ x < dst, μj x=μ x := fun x hx => wrote_rest (Or.inl hx)
    have hreadj : μj (a+j)=(codes j : ℤ) := by
      rw [hkeep _ (by omega),hread j hj]
    have hpj : Powers μj powers (2*N) := by
      intro k hk
      rw [hkeep _ (by omega),hpowers k hk]
    have hm := hcodes j hj
    have hpow : 2^(2*N) ≤ 2^(2*N+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hcodeWord : (codes j : ℤ) < lim.word :=
      (Int.ofNat_lt.mpr hm).trans_le ((Int.ofNat_le.mpr hpow).trans hword)
    have hv := LightTernaryRank.partialRank_le N (codes j) N
    have hvalueWord : (LightTernaryRank.partialRank N (codes j) N : ℤ) ≤ lim.word := by
      omega
    have hc := LightTernaryRank.meets (d := d+1) hrank hdigit herase μj hw
      (by omega) hword hscalar hpj hm (by omega)
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (codes j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, μj,hreadj,LightTernaryRank.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [μj,hreadj,LightTernaryRank.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, μj,hreadj,LightTernaryRank.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, μj,LightTernaryRank.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [μj,LightTernaryRank.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, μj,LightTernaryRank.time] <;> omega)
      on_goal -1 => (rintro out ν ⟨hout,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst ν
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+j) (values N codes j) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout,values,LightTernaryRank.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hout,values,LightTernaryRank.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hout,values,LightTernaryRank.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(codes j : ℤ),out,?_⟩
    simp [Inv,update_frame_setLocal,wrote_succ,μj]
  case done =>
    rintro _ _ ⟨code,result,rfl⟩
    exact ⟨fun j hj => wrote_done hj,fun x hx => wrote_rest hx⟩
  case bound =>
    rintro j _ hj _ ⟨code,result,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

/-- In particular, the constructed table contains actual word ranks. -/
theorem meets_words {pMain pRank pDigit pErase N a n powers dst d : ℕ}
    (hmain : P[pMain]?=some (body pRank))
    (hrank : P[pRank]?=some (LightTernaryRank.body pDigit))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (words : ℕ → TritWord N)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ dst) (hp : powers+(2*N+1) ≤ dst)
    (hdst : dst+n ≤ lim.space)
    (hword : ((2^(2*N+1) : ℕ) : ℤ) ≤ lim.word)
    (hscalar : ((2*N+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (a+j)=(address (words j) : ℤ))
    (hpowers : Powers μ powers (2*N))
    (hdepth : d+2*N+3 ≤ lim.depth) :
    Meets lim P pMain d [N,a,n,powers,dst] μ (time N n)
      (fun _ ν => (∀ j < n, ν (dst+j)=(rank (words j) : ℤ)) ∧
        SameOutside μ ν dst n) := by
  have h := meets hmain hrank hdigit herase μ (fun j => address (words j))
    hw ha hp hdst hword hscalar hread hpowers
    (fun j _ => address_lt_pow_two (words j)) hdepth
  simpa only [values,LightTernaryRank.partialRank_address] using h

def program : Program := [body 1,LightTernaryRank.body 2,
  LightTernaryCodes.digitBody 3,LightMaskErase.body 3]

theorem time_bound (N n : ℕ) : time N n ≤ 2000*(N+1)^2*(n+1) := by
  unfold time LightTernaryRank.time LightTernaryCodes.digitTime LightMaskErase.time
  nlinarith

end ThreeSum.LightTernaryRankTable
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


