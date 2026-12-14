-- Prove2me | Definitions.hex_3d.hex_f8.Def_WSubmissionThreeSumLightTernaryLookup
-- name    : WSubmissionThreeSumLightTernaryLookup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:51:43.759671+00:00
-- url     : https://prove2.me/theorems/3df8ac70-7053-5fe9-8ea9-17cae9b59442
-- title:
--   W module Submission.ThreeSum.LightTernaryLookup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_4e.hex_4a.Def_WSubmissionThreeSumLightBandLookup
import Definitions.hex_3c.hex_17.Def_WSubmissionThreeSumLightTernaryCell
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual logarithmic compact-bank address lookup

The bank's word codes occupy a strictly increasing memory segment. The
existing division-free machine search returns the compact ordinal of a
present code using a power-of-two table. The ambient numeric code range is
never scanned.
-/

namespace ThreeSum.LightTernaryLookup

open Light ThreeSum.LightSubsetAddress

theorem code_partition {n j : ℕ} (f : ℕ → ℤ) (hj : j < n)
    (hsorted : ∀ i k, i < k → k < n → f i < f k) :
    ThreeSum.BinarySearch.Partition f (f j) n (j + 1) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    by_cases hij : i = j
    · subst i
      rfl
    · exact (hsorted i j (by omega) hj).le
  · intro i hi hin
    exact hsorted j i (by omega) hin

variable {lim : Limits} {P : Program}

theorem code_meets {pSearch a n powers W L j d : ℕ}
    (hprog : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (a+i) = f i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i < k → k < n → f i < f k)
    (hj : j < n) (hL : L ≤ W) (hn : n < 2^L) (hd : d+L ≤ lim.depth) :
    Meets lim P pSearch d [a,n,f j,powers,L,0] μ (LightBandLookup.searchTime L)
      (fun r μ' => r = ((j+1 : ℕ) : ℤ) ∧ μ' = μ) :=
  LightBandLookup.search_meets hprog μ f (j+1) hw ha hspace hword hread hpowers
    (code_partition f hj hsorted) L 0 hL (by omega) (by omega) d hd

def body (pSearch pCell : ℕ) : Stmt :=
  .call pSearch [v 0,v 1,v 5,v 2,v 3,k 0] 9 ;;
  .call pSearch [v 0,v 1,v 6,v 2,v 3,k 0] 10 ;;
  .call pSearch [v 0,v 1,v 7,v 2,v 3,k 0] 11 ;;
  .call pCell [v 4,v 8 +' v 9 -' k 1,v 8 +' v 10 -' k 1,
    v 8 +' v 11 -' k 1] 0

def time (L : ℕ) : ℕ := 3 * LightBandLookup.searchTime L +
  LightTernaryCell.time + 150

/-- Three lower code lookups followed by the actual ternary value kernel.
For digits zero/one, irrelevant higher addresses can duplicate a lower code.
-/
theorem zeta_meets {pMain pSearch pCell a n powers W L src j0 j1 j2 d U : ℕ}
    (hmain : P[pMain]? = some (body pSearch pCell))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (hcell : P[pCell]? = some LightTernaryCell.zetaBody)
    (μ : ℕ → ℤ) (codes : ℕ → ℤ) (q : Fin 3) (f : Fin 3 → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hsrc : src+n ≤ lim.space)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (a+i) = codes i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i < k → k < n → codes i < codes k)
    (hj0 : j0 < n) (hj1 : j1 < n) (hj2 : j2 < n)
    (hr0 : μ (src+j0) = f 0) (hr1 : μ (src+j1) = f 1)
    (hr2 : μ (src+j2) = f 2)
    (hf : ∀ e, |f e| ≤ U) (hvalue : 4 * (U : ℤ) + 3 ≤ lim.word)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [a,n,powers,L,q.val,codes j0,codes j1,codes j2,src]
      μ (time L) (fun r μ' => r = ThreeSum.TernaryQuery.zetaDigit f q ∧ μ' = μ) := by
  have hc0 := code_meets hsearch μ codes hw ha hspace hword hread hpowers hsorted
    hj0 hL hn (d := d+1) (by omega)
  have hc1 := code_meets hsearch μ codes hw ha hspace hword hread hpowers hsorted
    hj1 hL hn (d := d+1) (by omega)
  have hc2 := code_meets hsearch μ codes hw ha hspace hword hread hpowers hsorted
    hj2 hL hn (d := d+1) (by omega)
  have hc := LightTernaryCell.zeta_meets (d := d+1) hcell q f hw
    (a0 := src+j0) (a1 := src+j1) (a2 := src+j2)
    (by omega) (by omega) (by omega) hr0 hr1 hr2 hf hvalue
  have ha0 : (src : ℤ)+((j0+1 : ℕ) : ℤ)-1 = ((src+j0 : ℕ) : ℤ) := by omega
  have ha1 : (src : ℤ)+((j1+1 : ℕ) : ℤ)-1 = ((src+j1 : ℕ) : ℤ) := by omega
  have ha2 : (src : ℤ)+((j2+1 : ℕ) : ℤ)-1 = ((src+j2 : ℕ) : ℤ) := by omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc0) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r0 μ0 ⟨h0,hm0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ0
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc1) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r1 μ1 ⟨h1,hm1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ1
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc2 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc2) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r2 μ2 ⟨h2,hm2⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ2
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,h1,h2,ha0,ha1,ha2, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [h0,h1,h2,ha0,ha1,ha2, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h0,h1,h2,ha0,ha1,ha2, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r μ' ⟨hr,hm⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hr,hm⟩

theorem inverse_meets {pMain pSearch pCell a n powers W L src j0 j1 j2 d U : ℕ}
    (hmain : P[pMain]? = some (body pSearch pCell))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (hcell : P[pCell]? = some LightTernaryCell.inverseBody)
    (μ : ℕ → ℤ) (codes : ℕ → ℤ) (q : Fin 3) (f : Fin 3 → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hsrc : src+n ≤ lim.space)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (a+i) = codes i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i < k → k < n → codes i < codes k)
    (hj0 : j0 < n) (hj1 : j1 < n) (hj2 : j2 < n)
    (hr0 : μ (src+j0) = f 0) (hr1 : μ (src+j1) = f 1)
    (hr2 : μ (src+j2) = f 2)
    (hf : ∀ e, |f e| ≤ U) (hvalue : 4 * (U : ℤ) + 3 ≤ lim.word)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [a,n,powers,L,q.val,codes j0,codes j1,codes j2,src]
      μ (time L) (fun r μ' => r = ThreeSum.TernaryQuery.inverseDigit f q ∧ μ' = μ) := by
  have hc0 := code_meets hsearch μ codes hw ha hspace hword hread hpowers hsorted
    hj0 hL hn (d := d+1) (by omega)
  have hc1 := code_meets hsearch μ codes hw ha hspace hword hread hpowers hsorted
    hj1 hL hn (d := d+1) (by omega)
  have hc2 := code_meets hsearch μ codes hw ha hspace hword hread hpowers hsorted
    hj2 hL hn (d := d+1) (by omega)
  have hc := LightTernaryCell.inverse_meets (d := d+1) hcell q f hw
    (a0 := src+j0) (a1 := src+j1) (a2 := src+j2)
    (by omega) (by omega) (by omega) hr0 hr1 hr2 hf hvalue
  have ha0 : (src : ℤ)+((j0+1 : ℕ) : ℤ)-1 = ((src+j0 : ℕ) : ℤ) := by omega
  have ha1 : (src : ℤ)+((j1+1 : ℕ) : ℤ)-1 = ((src+j1 : ℕ) : ℤ) := by omega
  have ha2 : (src : ℤ)+((j2+1 : ℕ) : ℤ)-1 = ((src+j2 : ℕ) : ℤ) := by omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc0 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc0) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r0 μ0 ⟨h0,hm0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ0
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc1 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc1) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r1 μ1 ⟨h1,hm1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ1
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc2 _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc2) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r2 μ2 ⟨h2,hm2⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ2
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,h1,h2,ha0,ha1,ha2, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [h0,h1,h2,ha0,ha1,ha2, LightBandLookup.searchTime,LightTernaryCell.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h0,h1,h2,ha0,ha1,ha2, LightBandLookup.searchTime,LightTernaryCell.time] <;> omega)
    on_goal -1 => (rintro r μ' ⟨hr,hm⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hr,hm⟩


def program : Program := [body 1 2, LightBandLookup.searchBody 1,
  LightTernaryCell.zetaBody]

theorem time_bound (L : ℕ) : time L ≤ 600 * (L+1) := by
  unfold time LightBandLookup.searchTime LightTernaryCell.time
  omega

end ThreeSum.LightTernaryLookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


