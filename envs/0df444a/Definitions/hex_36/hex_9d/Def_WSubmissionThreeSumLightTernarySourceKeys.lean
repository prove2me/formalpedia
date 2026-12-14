-- Prove2me | Definitions.hex_36.hex_9d.Def_WSubmissionThreeSumLightTernarySourceKeys
-- name    : WSubmissionThreeSumLightTernarySourceKeys
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:04:33.731084+00:00
-- url     : https://prove2.me/theorems/369d9006-bfcc-50f5-8220-6d6d6bfd8890
-- title:
--   W module Submission.ThreeSum.LightTernarySourceKeys
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_3d.hex_f8.Def_WSubmissionThreeSumLightTernaryLookup
import Definitions.hex_7a.hex_46.Def_WSubmissionThreeSumLightHistogram
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Compact histogram keys from the actual source join

Each join record consists of an original position and a dictionary index.
The dictionary index selects its canonical word code. The actual binary
search converts that code to the compact bank ordinal. Every join record
is visited, including records with equal values or equal word codes.
-/

namespace ThreeSum.LightTernarySourceKeys

open Light ThreeSum.LightSubsetAddress

set_option maxHeartbeats 2000000

variable {lim : Limits} {P : Program}

def roundBody (pSearch : ℕ) : Stmt :=
  .call pSearch [v 0,v 1,M (v 6 +' M (v 4 +' k 2 *' v 9 +' k 1)),
    v 2,v 3,k 0] 10 ;;
  .store (v 8 +' v 9) (v 10 -' k 1)

/-- Arguments: bank codes/count, powers, search width, interleaved join
records/count, dictionary word codes/count, destination compact keys. -/
def body (pSearch : ℕ) : Stmt := .for 9 (v 5) (roundBody pSearch)

def time (L count : ℕ) : ℕ := count*(LightBandLookup.searchTime L+200)+20

def Inv (μ : ℕ → ℤ) (a bank powers L pairs count words wordCount dst : ℕ)
    (key : ℕ → ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ r : ℤ, σ = ⟨frame [a,bank,powers,L,pairs,count,words,wordCount,dst,j,r],
    wrote μ dst (fun i => (key i : ℤ)) j⟩

theorem meets {pMain pSearch a bank powers W L pairs count words wordCount dst d : ℕ}
    (hmain : P[pMain]? = some (body pSearch))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (codes : ℕ → ℕ) (position key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+bank ≤ dst) (hpair : pairs+2*count ≤ dst)
    (hwords : words+wordCount ≤ dst) (hpows : powers+(W+1) ≤ dst)
    (hdst : dst+count ≤ lim.space)
    (hword : ((bank+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hcodes : ∀ i < bank, μ (a+i) = (codes i : ℤ))
    (hpairRead : ∀ i < count, μ (pairs+2*i+1) = (position i : ℤ))
    (hposition : ∀ i < count, position i < wordCount)
    (hwordRead : ∀ i < count, μ (words+position i) = (codes (key i) : ℤ))
    (hkey : ∀ i < count, key i < bank)
    (hcodeBound : ∀ i < bank, codes i < 2^W)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i < k → k < bank → codes i < codes k)
    (hL : L ≤ W) (hn : bank < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [a,bank,powers,L,pairs,count,words,wordCount,dst] μ
      (time L count) (fun _ μ' =>
        (∀ i < count, μ' (dst+i) = (key i : ℤ)) ∧ SameOutside μ μ' dst count) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ a bank powers L pairs count words wordCount dst key)
    count (LightBandLookup.searchTime L+185) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,?_⟩
    simp [Inv,update_frame_setLocal,wrote_zero]
    change frame [(a : ℤ),bank,powers,L,pairs,count,words,wordCount,dst,0] =
      frame ([(a : ℤ),bank,powers,L,pairs,count,words,wordCount,dst,0] ++ [0])
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j _ hj _ ⟨r,rfl⟩
    let μj := wrote μ dst (fun i => (key i : ℤ)) j
    have hkeep : ∀ x < dst, μj x = μ x := by
      intro x hx
      exact wrote_rest (Or.inl hx)
    have hcodesj : ∀ i < bank, μj (a+i) = (codes i : ℤ) := by
      intro i hi
      rw [hkeep _ (by omega),hcodes i hi]
    have hpairj : μj (pairs+2*j+1) = (position j : ℤ) := by
      rw [hkeep _ (by omega),hpairRead j hj]
    have hwordj : μj (words+position j) = (codes (key j) : ℤ) := by
      rw [hkeep _ (by have hh := hposition j hj; omega),hwordRead j hj]
    have hp : Powers μj powers W := by
      intro i hi
      rw [hkeep _ (by omega),hpowers i hi]
    have hsort : ∀ i k, i < k → k < bank →
        (codes i : ℤ) < (codes k : ℤ) := by
      intro i k hik hk
      exact_mod_cast hsorted i k hik hk
    have hc := LightTernaryLookup.code_meets (d := d+1) hsearch μj
      (fun i => (codes i : ℤ)) hw (by omega) (by omega) hword hcodesj hp hsort
      (hkey j hj) hL hn (by omega)
    have hpj := hposition j hj
    have hkj := hkey j hj
    have hcb := hcodeBound (key j) hkj
    have hpow : 2^W ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hcodeWord : (codes (key j) : ℤ) ≤ lim.word := by
      have hh : codes (key j) ≤ bank+2^(W+1)+16 := by omega
      exact (Int.ofNat_le.mpr hh).trans hword
    have hpairAddr : ((pairs : ℤ)+2*(j : ℤ)+1).toNat = pairs+2*j+1 := by
      norm_cast
    have hwordAddr : ((words : ℤ)+(position j : ℤ)).toNat = words+position j := by
      norm_cast
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, μj,hpairAddr,hwordAddr,hpairj,hwordj, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [μj,hpairAddr,hwordAddr,hpairj,hwordj, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, μj,hpairAddr,hwordAddr,hpairj,hwordj, LightBandLookup.searchTime] <;> omega)
      on_goal -1 => (rintro out μ' ⟨hout,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ'
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+j) (key j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout,LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hout,LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hout,LightBandLookup.searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,out,?_⟩
    simp [Inv,update_frame_setLocal,wrote_succ,μj]
  case done =>
    rintro _ _ ⟨r,rfl⟩
    refine ⟨?_,?_⟩
    · intro j hj
      change wrote μ dst (fun i => (key i : ℤ)) count (dst+j) = (key j : ℤ)
      exact wrote_done hj
    · intro x hx
      change wrote μ dst (fun i => (key i : ℤ)) count x = μ x
      exact wrote_rest hx
  case bound =>
    rintro j _ hj _ ⟨r,rfl⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1,LightBandLookup.searchBody 1]

theorem time_bound (L count : ℕ) : time L count ≤ 500*(L+1)*(count+1) := by
  unfold time LightBandLookup.searchTime
  nlinarith

end ThreeSum.LightTernarySourceKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


