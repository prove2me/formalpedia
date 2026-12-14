-- Prove2me | Definitions.hex_af.hex_52.Def_WSubmissionThreeSumLightLocalParameters
-- name    : WSubmissionThreeSumLightLocalParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:15:26.215277+00:00
-- url     : https://prove2.me/theorems/af524ca0-1fea-5093-bdf9-778076f69780
-- title:
--   W module Submission.ThreeSum.LightLocalParameters
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_5a.hex_29.Def_WSubmissionThreeSumLightLocalCounts
import Definitions.hex_bb.hex_d5.Def_WSubmissionThreeSumLightSelectedPrime
import Definitions.hex_f3.hex_58.Def_WSubmissionThreeSumLightSmallDivide
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Complete local integer parameter initialization

From the microblock half-size this program constructs the graph counts,
selects the deterministic prime, and computes the exact separable bucket
cap. The first six output cells are the graph counts; the next two contain
the prime and cap. Scratch may be reused by every stage.
-/

namespace ThreeSum.LightLocalParameters

open Light LocalCoverBounds

def numerator (h : ℕ) : ℕ :=
  4*(localPrime h+vertexCount (512*h) h)+localPrime h-1

def values (h : ℕ) : List ℤ :=
  LightLocalCounts.values h ++ [(localPrime h : ℤ),localBucketCap h]

def body (pCounts pPrime pDiv : ℕ) : Stmt :=
  .call pCounts [v 0,v 1,v 2] 3 ;;
  .call pPrime [v 3,v 2] 4 ;;
  .set 5 (M (v 1 +' k 1)) ;;
  .set 6 (k 4 *' (v 4 +' v 5) +' v 4 -' k 1) ;;
  .call pDiv [v 6,v 4] 7 ;;
  .store (v 1 +' k 6) (v 4) ;;
  .store (v 1 +' k 7) (v 7) ;;
  .set 0 (v 4)

def time (h : ℕ) : ℕ := LightLocalCounts.time h+
  LightSelectedPrime.time (localThreshold h)+
  LightSmallDivide.time (numerator h) (localPrime h)+200

def space (work h : ℕ) : ℕ :=
  max (LightLocalCounts.space work h) (LightSelectedPrime.space work (localThreshold h))

def word (h : ℕ) : ℕ := LightLocalCounts.word h+
  LightSelectedPrime.word (localThreshold h)+20*(localPrime h+vertexCount (512*h) h+1)

structure Procs (P : Program) (pMain : ℕ) where
  pCounts : ℕ
  pPrime : ℕ
  pDiv : ℕ
  counts : LightLocalCounts.Procs P pCounts
  prime : LightSelectedPrime.Procs P pPrime
  divide : P[pDiv]? = some LightSmallDivide.body
  main : P[pMain]? = some (body pCounts pPrime pDiv)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {h dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+5 ≤ lim.depth)
    (hout : dst+8 ≤ work) (hspace : space work h ≤ lim.space)
    (hword : (word h : ℤ) ≤ lim.word) :
    Meets lim P pMain d [h,dst,work] μ (time h)
      (fun r μ' => r = (localPrime h : ℤ) ∧ Seg μ' dst (values h) ∧
        KeptBut μ μ' work dst 8) := by
  have hcs : LightLocalCounts.space work h ≤ lim.space := (le_max_left _ _).trans hspace
  have hps : LightSelectedPrime.space work (localThreshold h) ≤ lim.space := (le_max_right _ _).trans hspace
  have hcw : (LightLocalCounts.word h : ℤ) ≤ lim.word := by
    have hn : LightLocalCounts.word h ≤ word h := by unfold word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hpw : (LightSelectedPrime.word (localThreshold h) : ℤ) ≤ lim.word := by
    have hn : LightSelectedPrime.word (localThreshold h) ≤ word h := by unfold word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hnumw : ((numerator h+localPrime h+2 : ℕ) : ℤ) ≤ lim.word := by
    have hn : numerator h+localPrime h+2 ≤ word h := by unfold numerator word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hsmall : ((20*(localPrime h+vertexCount (512*h) h+1) : ℕ) : ℤ) ≤ lim.word := by
    have hn : 20*(localPrime h+vertexCount (512*h) h+1) ≤ word h := by unfold word; omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hp := localPrime_pos h
  have hN := localThreshold_pos h
  have hwork : work ≤ lim.space := by unfold LightLocalCounts.space at hcs; omega
  have hhsize : 512*h+1 ≤ LightPascal.tableSize (512*h) := by
    unfold LightPascal.tableSize
    nlinarith
  have hh : h < lim.space := by unfold LightLocalCounts.space at hcs; omega
  have hNWord : (localThreshold h : ℤ) ≤ lim.word := by
    have hh : 100*((localThreshold h : ℤ)+1) ≤ lim.word := by
      simpa [LightSelectedPrime.word] using hpw
    omega
  have hnumEq : (4 : ℤ)*((localPrime h : ℤ)+(vertexCount (512*h) h : ℤ))+
      (localPrime h : ℤ)-1 = (numerator h : ℤ) := by unfold numerator; omega
  have hcapEq : numerator h/localPrime h = localBucketCap h := by
    rfl
  have hcapLe : localBucketCap h ≤ numerator h := by
    rw [← hcapEq]
    exact Nat.div_le_self _ _
  have hcapWord : (localBucketCap h : ℤ) ≤ lim.word := by omega
  apply Meets.of_body S.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (S.counts.meets (d := d+1) (μ := μ) (h := h) (dst := dst) (work := work) hw (by omega) (by omega) hcs hcw _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (S.counts.meets (d := d+1) (μ := μ) (h := h) (dst := dst) (work := work) hw (by omega) (by omega) hcs hcw) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro threshold μ₁ ⟨ht,hseg,hkept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (S.prime.meets (d := d+1) (μ := μ₁) (N := localThreshold h) (free := work) hw (by omega) hN hps hpw _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (S.prime.meets (d := d+1) (μ := μ₁) (N := localThreshold h) (free := work) hw (by omega) hN hps hpw) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht] <;> first | omega | (ring_nf; omega)) | omega | (simp [ht] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, ht] <;> omega)
    on_goal -1 => (rintro pval μ₂ ⟨hpval,hpool,hkept₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpval' : pval = (localPrime h : ℤ) := hpval
  have hseg₂ : Seg μ₂ dst (LightLocalCounts.values h) := by
    apply hseg.congr
    intro i hi
    have hi' : i < 6 := by simpa [LightLocalCounts.values] using hi
    exact hkept₂ _ (by omega)
  have hvread : μ₂ (dst+1) = (vertexCount (512*h) h : ℤ) := by
    simpa [LightLocalCounts.values] using hseg₂ 1 (by simp [LightLocalCounts.values])
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (vertexCount (512*h) h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hvread] <;> first | omega | (ring_nf; omega)) | omega | (simp [hvread] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hvread] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (numerator h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval',hnumEq] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpval',hnumEq] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hpval',hnumEq] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := numerator h) (b := localPrime h) S.divide μ₂ hnumw _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := numerator h) (b := localPrime h) S.divide μ₂ hnumw) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpval'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hpval'] <;> omega)
    on_goal -1 => (rintro cap μ₃ ⟨hcap,hmem₃⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  have hcap' : cap = (localBucketCap h : ℤ) := by simpa [hcapEq] using hcap
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+6) (localPrime h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpval'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hpval'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst+7) (localBucketCap h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcap'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hcap'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hcap'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (localPrime h : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpval'] <;> first | omega | (ring_nf; omega)) | omega | (simp [hpval'] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hpval'] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · simpa [values,LightLocalCounts.values] using
      ((hseg₂.snoc (localPrime h : ℤ)).snoc (localBucketCap h : ℤ))
  · intro a ha
    change Function.update (Function.update μ₂ (dst+6) _) (dst+7) _ a = μ a
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact (hkept₂ a ha.1).trans (hkept₁ a ⟨ha.1,by omega⟩)

def program : Program :=
  [body 1 9 14,LightLocalCounts.body 2,LightSubsetSetup.body 3 7 8,
    LightPascal.buildBody 4 5,fillBody,LightPascal.rowBody 6,LightArray.linearBody,
    powTableBody,LightSubsetAddress.rankBody 8,
    LightSelectedPrime.body 10 11,sqrtBody,LightPrimePool.body 12,
    LightPrimality.body 13,emodBody,LightSmallDivide.body]

def procs : Procs program 0 :=
  ⟨1,9,14,⟨2,3,4,5,6,7,8,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨10,11,rfl,⟨12,⟨13,rfl,rfl⟩,rfl⟩,rfl⟩,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {h dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+5 ≤ lim.depth)
    (hout : dst+8 ≤ work) (hspace : space work h ≤ lim.space)
    (hword : (word h : ℤ) ≤ lim.word) :
    Meets lim program 0 d [h,dst,work] μ (time h)
      (fun r μ' => r = (localPrime h : ℤ) ∧ Seg μ' dst (values h) ∧
        KeptBut μ μ' work dst 8) := procs.meets hw hd hout hspace hword

end ThreeSum.LightLocalParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


