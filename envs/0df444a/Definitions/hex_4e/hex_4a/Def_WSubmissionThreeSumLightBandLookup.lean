-- Prove2me | Definitions.hex_4e.hex_4a.Def_WSubmissionThreeSumLightBandLookup
-- name    : WSubmissionThreeSumLightBandLookup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:50:01.249556+00:00
-- url     : https://prove2.me/theorems/4e4a1fe5-34a2-5a81-aab9-ddd25043ef56
-- title:
--   W module Submission.ThreeSum.LightBandLookup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_19.hex_ed.Def_WSubmissionThreeSumBinarySearch
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Division-free binary interval lookup in actual machine syntax

The search descends a constructed powers-of-two table and extends a known
prefix by one power at a time. Every tested endpoint is an explicit bounded
memory load. Neither natural-number division nor a function-valued memory
oracle is a machine operation. `search_meets` identifies its returned prefix
with any valid sorted partition, and hence with `BinarySearch.upperBound`.
-/

namespace ThreeSum.LightBandLookup

open Light ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: lower-endpoint base, length, query, powers base, remaining
width, accepted prefix. Locals 6 and 7 hold the next bit and candidate. -/
def searchBody (pSelf : ℕ) : Stmt :=
  .ite (k 0 <' v 4)
    (.set 6 (v 4 -' k 1) ;;
      .set 7 (v 5 +' M (v 3 +' v 6)) ;;
      .ite (v 7 ≤' v 1)
        (.ite (v 2 <' M (v 0 +' v 7 -' k 1))
          (.call pSelf [v 0,v 1,v 2,v 3,v 6,v 5] 0)
          (.call pSelf [v 0,v 1,v 2,v 3,v 6,v 7] 0))
        (.call pSelf [v 0,v 1,v 2,v 3,v 6,v 5] 0))
    (.set 0 (v 5))

def searchTime (L : ℕ) : ℕ := 120*L+30

theorem search_meets {pSearch a n powers W : ℕ} {x : ℤ}
    (hprog : P[pSearch]? = some (searchBody pSearch))
    (μ : ℕ → ℤ) (f : ℕ → ℤ) (K : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (a+i) = f i)
    (hpowers : Powers μ powers W)
    (hpart : BinarySearch.Partition f x n K) :
    ∀ L k : ℕ, L ≤ W → k ≤ K → K < k+2^L →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pSearch d [a,n,x,powers,L,k] μ (searchTime L)
        (fun r μ' => r = (K : ℤ) ∧ μ' = μ) := by
  obtain ⟨hKn,hpre,hpost⟩ := hpart
  have hnWord : (n : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (by omega : n ≤ lim.space)).trans hw
  intro L
  induction L with
  | zero =>
      intro k hL hk hgap d hd
      have heq : k = K := by simp only [Nat.pow_zero] at hgap; omega
      apply Meets.of_body hprog
      unfold searchBody searchTime
      refine Ends.iteLast (fun h => False.elim (by simp at h)) (fun _ => ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (k : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [heq],rfl⟩
  | succ L ih =>
      intro k hL hk hgap d hd
      have hLW : L ≤ W := by omega
      have hpower := hpowers L hLW
      have hpPos : 0 < (2 : ℕ)^L := Nat.two_pow_pos _
      have hpLe : 2^L ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmidWord : ((k+2^L : ℕ) : ℤ) ≤ lim.word := by
        exact (Int.ofNat_le.mpr (by omega : k+2^L ≤ n+2^(W+1)+16)).trans hword
      have hmidCast : (k : ℤ)+μ (powers+L) = ((k+2^L : ℕ) : ℤ) := by
        rw [hpower]
        push_cast
        rfl
      have hpowerNonneg : (0 : ℤ) ≤ μ (powers+L) := by
        rw [hpower]
        exact Int.natCast_nonneg _
      have hpowerWord : μ (powers+L) ≤ lim.word := by
        rw [hpower]
        exact (Int.ofNat_le.mpr (by omega : 2^L ≤ n+2^(W+1)+16)).trans hword
      have hmidNonneg : (0 : ℤ) ≤ (k : ℤ)+μ (powers+L) := by omega
      have hmidBound : (k : ℤ)+μ (powers+L) ≤ lim.word := by
        rw [hmidCast]
        exact hmidWord
      have hpowerIntNonneg : (0 : ℤ) ≤ (2 : ℤ)^L := by positivity
      have hmidIntBound : (k : ℤ)+(2 : ℤ)^L ≤ lim.word := by exact_mod_cast hmidWord
      have hdouble : 2^(L+1) = 2^L+2^L := by ring
      rw [hdouble] at hgap
      apply Meets.of_body hprog
      unfold searchBody searchTime
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.setToThen (k+2^L : ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmidCast,searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hmidCast,searchTime] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, hmidCast,searchTime] <;> omega)
        try with_unfolding_none refine Ends.skip ?_)
      (focus
        (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
        refine Ends.iteIffThen (((k+2^L : ℕ) : ℤ) ≤ (n : ℤ)) (fun hmnZ => ?_) (fun hmnZ => ?_) ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (focus
                        try have := Std.space_le (by assumption)
                        try have := Std.const_le (by assumption)
                        simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
        all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
      · have hmn : k+2^L ≤ n := by exact_mod_cast hmnZ
        have hmRead := hread (k+2^L-1) (by omega)
        have hmAddr : (a : ℤ)+((k+2^L : ℕ) : ℤ)-1 =
            ((a+(k+2^L-1) : ℕ) : ℤ) := by omega
        have hmNat : ((a : ℤ)+((k+2^L : ℕ) : ℤ)-1).toNat =
            a+(k+2^L-1) := by rw [hmAddr,Int.toNat_natCast]
        have hmNat' : ((a : ℤ)+((k : ℤ)+(2 : ℤ)^L)-1).toNat =
            a+(k+2^L-1) := by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using hmNat
        have hmIntBound : (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) ≤ lim.word := by
          have hn : a+(k+2^L) ≤ lim.space := by omega
          exact (by exact_mod_cast hn : (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) ≤ (lim.space : ℤ)).trans hw
        have hmIntLower : 1 ≤ (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) := by
          have hp : 0 < (2 : ℤ)^L := by positivity
          omega
        have hmIntSpace : (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) ≤ (lim.space : ℤ) := by
          exact_mod_cast (show a+(k+2^L) ≤ lim.space by omega)
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          refine Ends.iteIffThen (x < f (k+2^L-1)) (fun htest => ?_) (fun htest => ?_) ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmNat',hmRead,searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hmNat',hmRead,searchTime] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, hmNat',hmRead,searchTime] <;> omega)
          all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
        · have hkm : K < k+2^L := by
            by_contra h
            have hh := hpre (k+2^L-1) (by omega)
            omega
          (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            first | refine Ends.callToThen (ih k hLW hk hkm (d+1) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ih k hLW hk hkm (d+1) (by omega)) ?_ ?_ ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => omega
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
            on_goal -1 => (rintro r μ' ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
          exact ⟨hr,hmem⟩
        · have hmk : k+2^L ≤ K := by
            by_contra h
            exact htest (hpost (k+2^L-1) (by omega) (by omega))
          (focus
            (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
            first | refine Ends.callToThen (ih (k+2^L) hLW hmk (by omega) (d+1) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ih (k+2^L) hLW hmk (by omega) (d+1) (by omega)) ?_ ?_ ?_ ?_
            on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
            on_goal -1 => omega
            on_goal -1 => (focus
                            try have := Std.space_le (by assumption)
                            try have := Std.const_le (by assumption)
                            simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
            on_goal -1 => (rintro r μ' ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
          exact ⟨hr,hmem⟩
      · have hkm : K < k+2^L := by omega
        (focus
          (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
          first | refine Ends.callToThen (ih k hLW hk hkm (d+1) (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ih k hLW hk hkm (d+1) (by omega)) ?_ ?_ ?_ ?_
          on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
          on_goal -1 => omega
          on_goal -1 => (focus
                          try have := Std.space_le (by assumption)
                          try have := Std.const_le (by assumption)
                          simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
          on_goal -1 => (rintro r μ' ⟨hr,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
        exact ⟨hr,hmem⟩

/-- `0` represents a miss; `i+1` represents interval number `i`. -/
def result (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ) : ℕ :=
  ((BinarySearch.locate lo hi n x).map Nat.succ).getD 0

theorem result_le (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j) : result lo hi n x ≤ n := by
  unfold result
  cases h : BinarySearch.locate lo hi n x with
  | none => simp
  | some i =>
      have hh := BinarySearch.locate_sound lo hi n x hsorted h
      simp only [Option.map_some,Option.getD_some]
      omega

/-- Arguments: lower base, upper base, size, query, powers base, width. -/
def body (pSearch : ℕ) : Stmt :=
  .call pSearch [v 0,v 2,v 3,v 4,v 5,k 0] 6 ;;
  .ite (k 0 <' v 6)
    (.ite (M (v 1 +' v 6 -' k 1) <' v 3)
      (.set 0 (k 0)) (.set 0 (v 6)))
    (.set 0 (k 0))

def time (L : ℕ) : ℕ := searchTime L+100

theorem meets {pMain pSearch a b n powers W L d : ℕ} {x : ℤ}
    (hmain : P[pMain]? = some (body pSearch))
    (hsearch : P[pSearch]? = some (searchBody pSearch))
    (μ : ℕ → ℤ) (lo hi : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hb : b+n ≤ lim.space)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hreadLo : ∀ i < n, μ (a+i) = lo i)
    (hreadHi : ∀ i < n, μ (b+i) = hi i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [a,b,n,x,powers,L] μ (time L)
      (fun r μ' => r = (result lo hi n x : ℤ) ∧ μ' = μ) := by
  have hpart := BinarySearch.upperBound_correct lo n x hsorted
  have hkn := hpart.1
  have hcall := search_meets hsearch μ lo (BinarySearch.upperBound lo n x)
    hw ha hspace hword hreadLo hpowers hpart L 0 hL (by omega) (by omega)
    (d+1) (by omega)
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
    on_goal -1 => (rintro count μ' ⟨hcount,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ'
  subst count
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen ((0 : ℤ) < (BinarySearch.upperBound lo n x : ℤ)) (fun hkZ => ?_) (fun hkZ => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · have hk : 0 < BinarySearch.upperBound lo n x := by exact_mod_cast hkZ
    have hread := hreadHi (BinarySearch.upperBound lo n x-1) (by omega)
    have haddr : (b : ℤ)+(BinarySearch.upperBound lo n x : ℤ)-1 =
        ((b+(BinarySearch.upperBound lo n x-1) : ℕ) : ℤ) := by omega
    have hnat : ((b : ℤ)+(BinarySearch.upperBound lo n x : ℤ)-1).toNat =
        b+(BinarySearch.upperBound lo n x-1) := by rw [haddr,Int.toNat_natCast]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.iteIffThen (hi (BinarySearch.upperBound lo n x-1) < x) (fun hh => ?_) (fun hh => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnat,hread,searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hnat,hread,searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hnat,hread,searchTime] <;> omega)
      all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [result,BinarySearch.locate,hk,not_le.mpr hh],rfl⟩
    · (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (BinarySearch.upperBound lo n x : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨?_,rfl⟩
      simp [result,BinarySearch.locate,hk,le_of_not_gt hh]
  · have hk : ¬0 < BinarySearch.upperBound lo n x := by exact_mod_cast hkZ
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [result,BinarySearch.locate,hk],rfl⟩

def program : Program := [body 1,searchBody 1]

theorem program_meets {a b n powers W L d : ℕ} {x : ℤ}
    (μ : ℕ → ℤ) (lo hi : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hb : b+n ≤ lim.space)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hreadLo : ∀ i < n, μ (a+i) = lo i)
    (hreadHi : ∀ i < n, μ (b+i) = hi i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim program 0 d [a,b,n,x,powers,L] μ (time L)
      (fun r μ' => r = (result lo hi n x : ℤ) ∧ μ' = μ) :=
  meets rfl rfl μ lo hi hw ha hb hspace hword hreadLo hreadHi hpowers hsorted hL hn hd

end ThreeSum.LightBandLookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


