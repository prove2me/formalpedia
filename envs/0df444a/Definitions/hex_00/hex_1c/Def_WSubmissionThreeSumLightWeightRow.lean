-- Prove2me | Definitions.hex_00.hex_1c.Def_WSubmissionThreeSumLightWeightRow
-- name    : WSubmissionThreeSumLightWeightRow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:43:22.900045+00:00
-- url     : https://prove2.me/theorems/001cf7b6-c903-52c3-a2c8-7438ee9495a6
-- title:
--   W module Submission.ThreeSum.LightWeightRow
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_bf.hex_d6.Def_WSubmissionThreeSumLightRadixDigit
import Definitions.hex_fd.hex_ae.Def_WSubmissionThreeSumWeightEnumeration
import Definitions.hex_2b.hex_a8.Def_WSubmissionThreeSumApspLangLibPowTable
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_ef.hex_cb.Def_WSubmissionThreeSumApspLangAssigns
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Reading one strided row of an ordered radix weight

The power table is ordinary memory. Each output coefficient is computed by
the checked radix-digit procedure; the caller supplies the table's exact
contents and this procedure preserves every cell outside its output row.
-/

namespace ThreeSum.LightWeightRow

open Light

set_option maxHeartbeats 1200000

def body (pDigit : ℕ) : Stmt :=
  .for 8 (v 7) (
    .call pDigit [v 2,M (v 3 +' (v 0 -' k 1 -' (v 4 +' v 5 *' v 8))),v 1] 9 ;;
    .store (v 6 +' v 8) (v 9))

def time (n k : ℕ) : ℕ := n*(LightRadixDigit.time k+100)+6
def word (W p k start stride : ℕ) : ℕ :=
  4*(k+p^(W+1)+p+W+start+stride+2)

def Inv (μ : ℕ → ℤ) (W p k powers start stride dst n i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,p,k,powers,start,stride,dst,n,i,r],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = (WeightEnumeration.digit p W k (start+stride*j) : ℤ)) ∧
    SameOutside μ μ' dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDigit pDivide : ℕ}
    (hmain : P[pMain]? = some (body pDigit))
    (hdigit : P[pDigit]? = some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]? = some LightSmallDivide.body)
    {μ : ℕ → ℤ} {W p k powers start stride dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hp : 1 ≤ p)
    (hspace : dst+n ≤ lim.space) (hpowers : powers+(W+1) ≤ lim.space)
    (hsep : Apart powers (W+1) dst n)
    (hword : (word W p k start stride : ℤ) ≤ lim.word)
    (hcoords : ∀ i < n, start+stride*i < W)
    (hread : ∀ e ≤ W, μ (powers+e) = ((p^e : ℕ) : ℤ)) :
    Meets lim P pMain d [W,p,k,powers,start,stride,dst,n] μ (time n k)
      (fun _ μ' =>
        (∀ i < n, μ' (dst+i) = (WeightEnumeration.digit p W k (start+stride*i) : ℤ)) ∧
        SameOutside μ μ' dst n) := by
  have hbudget (x : ℕ) (hx : x ≤ word W p k start stride) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hkWord := hbudget k (by unfold word; omega)
  have hpWord := hbudget p (by unfold word; omega)
  have hstrideWord := hbudget stride (by unfold word; omega)
  have hstartWord := hbudget start (by unfold word; omega)
  have hWWord := hbudget W (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ W p k powers start stride dst n) n
    (LightRadixDigit.time k+92) ?_ ?_ ?_ ?_
  · refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro i hi; omega
  · rintro i _ hi _ ⟨r,μ',rfl,written,kept⟩
    have hc := hcoords i hi
    let e := W-1-(start+stride*i)
    have he : e ≤ W := by unfold e; omega
    have hpbound : p^e ≤ p^(W+1) := Nat.pow_le_pow_right hp (by omega)
    have hpWord' := hbudget (p^e) (by unfold word; omega)
    have hmulWord : (stride : ℤ)*i ≤ lim.word := by
      have hh : stride*i ≤ W := by omega
      exact (by exact_mod_cast hh : (stride : ℤ)*i ≤ (W : ℤ)).trans hWWord
    have hmulNonneg : (0 : ℤ) ≤ (stride : ℤ)*i := by positivity
    have hcZ : (start : ℤ)+(stride : ℤ)*i < W := by exact_mod_cast hc
    have hsub : (W : ℤ)-1-((start : ℤ)+(stride : ℤ)*i) = (e : ℤ) := by
      have hs : e+(start+stride*i)+1=W := by unfold e; omega
      have hsZ : (e : ℤ)+((start : ℤ)+(stride : ℤ)*i)+1=W := by exact_mod_cast hs
      omega
    have haddr : ((powers : ℤ)+((W : ℤ)-1-((start : ℤ)+(stride : ℤ)*i))).toNat = powers+e := by
      rw [hsub,← Nat.cast_add,Int.toNat_natCast]
    have hpower : μ' (powers+e) = ((p^e : ℕ) : ℤ) := by
      rw [kept _ (by omega)]
      exact hread e he
    have hcallWord : (LightRadixDigit.word k (p^e) p : ℤ) ≤ lim.word := by
      apply hbudget
      unfold LightRadixDigit.word word
      omega
    have hcall := LightRadixDigit.meets (d := d+1) (k := k) (b := p^e) (p := p)
      hdigit hdivide μ' (by omega) hcallWord
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr,hsub,hpower,e,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [haddr,hsub,hpower,e,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, haddr,hsub,hpower,e,LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hvalue,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    have hv : value = (WeightEnumeration.digit p W k (start+stride*i) : ℤ) := hvalue
    have hvBound : WeightEnumeration.digit p W k (start+stride*i) ≤ k :=
      (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    have hvWord : (WeightEnumeration.digit p W k (start+stride*i) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr hvBound).trans hkWord
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+i) (WeightEnumeration.digit p W k (start+stride*i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hv,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hv,LightRadixDigit.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,value,
      Function.update μ' (dst+i) (WeightEnumeration.digit p W k (start+stride*i) : ℤ),
      by simp [update_frame_setLocal],?_,kept.update ⟨by omega,by omega⟩ _⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact written j hj
    · simp
  · rintro _ _ ⟨r,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨r,μ',rfl,_,_⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1,LightRadixDigit.body 2,LightSmallDivide.body]

theorem program_meets
    {μ : ℕ → ℤ} {W p k powers start stride dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hp : 1 ≤ p)
    (hspace : dst+n ≤ lim.space) (hpowers : powers+(W+1) ≤ lim.space)
    (hsep : Apart powers (W+1) dst n)
    (hword : (word W p k start stride : ℤ) ≤ lim.word)
    (hcoords : ∀ i < n, start+stride*i < W)
    (hread : ∀ e ≤ W, μ (powers+e) = ((p^e : ℕ) : ℤ)) :
    Meets lim program 0 d [W,p,k,powers,start,stride,dst,n] μ (time n k)
      (fun _ μ' =>
        (∀ i < n, μ' (dst+i) = (WeightEnumeration.digit p W k (start+stride*i) : ℤ)) ∧
        SameOutside μ μ' dst n) :=
  meets rfl rfl rfl hw hd hp hspace hpowers hsep hword hcoords hread

end ThreeSum.LightWeightRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


