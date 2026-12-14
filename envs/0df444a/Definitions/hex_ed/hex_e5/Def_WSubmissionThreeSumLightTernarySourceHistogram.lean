-- Prove2me | Definitions.hex_ed.hex_e5.Def_WSubmissionThreeSumLightTernarySourceHistogram
-- name    : WSubmissionThreeSumLightTernarySourceHistogram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:05:01.971862+00:00
-- url     : https://prove2.me/theorems/ede569e8-3be9-5c1a-b74c-896397c03fd8
-- title:
--   W module Submission.ThreeSum.LightTernarySourceHistogram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_36.hex_9d.Def_WSubmissionThreeSumLightTernarySourceKeys
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual compact source-bank histogram

The machine converts every interleaved join record to a compact bank key,
clears and increments the histogram, and multiplies each cell by the
common factorial weight of this fixed source type. It never scans the
ambient canonical-code range.
-/

namespace ThreeSum.LightTernarySourceHistogram

open Light ThreeSum.LightArray ThreeSum.LightSubsetAddress

set_option maxHeartbeats 2000000

variable {lim : Limits} {P : Program} {d : ℕ}

def scaleBody : Stmt :=
  pass 3 (v 1) (v 0) (v 2 *' M (v 0 +' v 3))

def scaleTime (n : ℕ) : ℕ := 20*n+10

theorem scale_meets {p base n U : ℕ} (hp : P[p]? = some scaleBody)
    (μ : ℕ → ℤ) (weight : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hbase : base+n ≤ lim.space)
    (hvalues : ∀ j < n, |μ (base+j)| ≤ U)
    (hweight : (weight : ℤ) ≤ lim.word)
    (hword : (weight : ℤ)*(U : ℤ) ≤ lim.word) :
    Meets lim P p d [base,n,weight] μ (scaleTime n) (fun _ μ' =>
      (∀ j < n, μ' (base+j) = (weight : ℤ)*μ (base+j)) ∧
        SameOutside μ μ' base n) := by
  apply Meets.of_body hp
  unfold scaleBody scaleTime
  refine Ends.pass (fun j => (weight : ℤ)*μ (base+j)) (fun j hj => ?_)
    ⟨fun j hj => wrote_done (f := fun j => (weight : ℤ)*μ (base+j)) hj,
      by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hbase rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  have hread := source_read (μ := μ) (f := fun j => (weight : ℤ)*μ (base+j))
    (show SourceSafe base base n from Or.inl rfl) hj
  have hprod : |(weight : ℤ)*μ (base+j)| ≤ (weight : ℤ)*(U : ℤ) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg weight)]
    exact mul_le_mul_of_nonneg_left (hvalues j hj) (Int.natCast_nonneg weight)
  have hb := abs_le.mp (hprod.trans hword)
  (focus
    try have := Std.space_le (by assumption)
    try have := Std.const_le (by assumption)
    simp [Limits.Addr, abs_le, -abs_mul, hread] <;> omega)

def body (pKeys pHist pScale : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 11 ;;
  .call pHist [v 8,v 9,v 5,v 1] 11 ;;
  .call pScale [v 9,v 1,v 10] 11

def time (L count bank : ℕ) : ℕ := LightTernarySourceKeys.time L count +
  LightHistogram.histogramTime count bank + scaleTime bank + 200

theorem meets {pMain pKeys pHist pScale pSearch pFill a bank powers W L
    pairs count words wordCount keyBase valueBase : ℕ}
    (hmain : P[pMain]? = some (body pKeys pHist pScale))
    (hkeys : P[pKeys]? = some (LightTernarySourceKeys.body pSearch))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (hhist : P[pHist]? = some (LightHistogram.histogramBody pFill))
    (hfill : P[pFill]? = some fillBody) (hscale : P[pScale]? = some scaleBody)
    (μ : ℕ → ℤ) (codes : ℕ → ℕ) (position key : ℕ → ℕ) (weight : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+bank ≤ keyBase) (hpair : pairs+2*count ≤ keyBase)
    (hwords : words+wordCount ≤ keyBase) (hpows : powers+(W+1) ≤ keyBase)
    (hkeysBefore : keyBase+count ≤ valueBase) (hvalues : valueBase+bank ≤ lim.space)
    (hword : ((bank+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hweight : (weight : ℤ) ≤ lim.word)
    (hweightedCount : (weight : ℤ)*(count : ℤ) ≤ lim.word)
    (hcodes : ∀ i < bank, μ (a+i) = (codes i : ℤ))
    (hpairRead : ∀ i < count, μ (pairs+2*i+1) = (position i : ℤ))
    (hposition : ∀ i < count, position i < wordCount)
    (hwordRead : ∀ i < count, μ (words+position i) = (codes (key i) : ℤ))
    (hkey : ∀ i < count, key i < bank)
    (hcodeBound : ∀ i < bank, codes i < 2^W)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i < k → k < bank → codes i < codes k)
    (hL : L ≤ W) (hn : bank < 2^L) (hd : d+L+2 ≤ lim.depth) :
    Meets lim P pMain d
      [a,bank,powers,L,pairs,count,words,wordCount,keyBase,valueBase,weight] μ
      (time L count bank) (fun _ ν =>
        (∀ r < bank, ν (valueBase+r) =
          (weight : ℤ)*(LightHistogram.count key r count : ℤ)) ∧
        ∀ x, (x < keyBase ∨ keyBase+count ≤ x) →
          (x < valueBase ∨ valueBase+bank ≤ x) → ν x = μ x) := by
  have hk := LightTernarySourceKeys.meets (d := d+1) hkeys hsearch μ codes position key
    hw ha hpair hwords hpows (by omega) hword hcodes hpairRead hposition hwordRead
    hkey hcodeBound hpowers hsorted hL hn (by omega)
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hk _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hk) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> omega)
    on_goal -1 => (rintro res μ₁ ⟨hkeyArray,hkeepKeys⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hh := LightHistogram.histogram_meets (d := d+1) hhist hfill key
    hw (by omega) (by omega) hvalues (by unfold Apart; omega) hkeyArray hkey
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hh) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> omega)
    on_goal -1 => (rintro res μ₂ ⟨hcounts,hkeepHist⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcountBound : ∀ j < bank, |μ₂ (valueBase+j)| ≤ count := by
    intro j hj
    rw [hcounts j hj,abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast LightHistogram.count_le key j count
  have hs := scale_meets (d := d+1) hscale μ₂ weight hw hvalues hcountBound
    hweight hweightedCount
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernarySourceKeys.time,LightHistogram.histogramTime, scaleTime] <;> omega)
    on_goal -1 => (rintro res ν ⟨hweighted,hkeepScale⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_⟩
  · intro r hr
    change ν (valueBase+r) = (weight : ℤ)*(LightHistogram.count key r count : ℤ)
    rw [hweighted r hr,hcounts r hr]
  · intro x hx hy
    exact (hkeepScale x hy).trans ((hkeepHist x hy).trans (hkeepKeys x hx))

def program : Program := [body 1 3 5,LightTernarySourceKeys.body 2,
  LightBandLookup.searchBody 2,LightHistogram.histogramBody 4,fillBody,scaleBody]

theorem time_bound (L count bank : ℕ) :
    time L count bank ≤ 1000*(L+1)*(count+bank+1) := by
  have h := LightTernarySourceKeys.time_bound L count
  unfold time LightHistogram.histogramTime LightHistogram.countTime fillTime scaleTime
  nlinarith

end ThreeSum.LightTernarySourceHistogram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


