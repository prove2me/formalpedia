-- Prove2me | Definitions.hex_05.hex_1d.Def_WSubmissionThreeSumLightTernaryGroupedSources
-- name    : WSubmissionThreeSumLightTernaryGroupedSources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:08:58.335264+00:00
-- url     : https://prove2.me/theorems/051def44-64cd-5a0f-a4e5-55c5c091c8b4
-- title:
--   W module Submission.ThreeSum.LightTernaryGroupedSources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_ed.hex_e5.Def_WSubmissionThreeSumLightTernarySourceHistogram
import Definitions.hex_77.hex_8c.Def_WSubmissionThreeSumLightTernaryGroupedSourceKeys
import Definitions.hex_c0.hex_65.Def_WSubmissionThreeSumTernaryWeightedPhysicalSources
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual original-weight gathering and compact factorial source-bank construction. -/

namespace ThreeSum.LightTernaryGroupedSources

open Light ThreeSum.LightSubsetAddress

set_option maxHeartbeats 3000000

variable {lim : Limits} {P : Program} {d : ℕ}

def body (pKeys pHist pScale : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 13,v 14] 15 ;;
  .call pHist [v 8,v 4,v 10,v 5,v 9,v 1 *' v 14,v 11] 15 ;;
  .call pScale [v 9,v 1 *' v 14,v 12] 15

def time (L count bank groups : ℕ) : ℕ := LightTernaryGroupedSourceKeys.time L count+
  LightTernaryWeightedHistogram.time count (groups*bank)+
  LightTernarySourceHistogram.scaleTime (groups*bank)+250

theorem meets {pMain pKeys pHist pScale pSearch pFill a bank powers W L
    pairs count words wordCount keyBase valueBase weightBase originalCount U groupBase groups : ℕ}
    (hmain : P[pMain]?=some (body pKeys pHist pScale))
    (hkeys : P[pKeys]?=some (LightTernaryGroupedSourceKeys.body pSearch))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (hhist : P[pHist]?=some (LightTernaryWeightedHistogram.body pFill))
    (hfill : P[pFill]?=some fillBody)
    (hscale : P[pScale]?=some LightTernarySourceHistogram.scaleBody)
    (μ : ℕ → ℤ) (codes : ℕ → ℕ) (dictionaryPosition originalPosition key group : ℕ → ℕ)
    (weight : ℕ → ℤ) (factor : ℕ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+bank≤keyBase) (hpair : pairs+2*count≤keyBase)
    (hwords : words+wordCount≤keyBase) (hpows : powers+(W+1)≤keyBase)
    (hweightArray : weightBase+originalCount≤keyBase)
    (hgroupArray : groupBase+wordCount≤keyBase)
    (hgroupRead : ∀ i<count, μ (groupBase+dictionaryPosition i)=(group i : ℤ))
    (hgroupLt : ∀ i<count, group i<groups)
    (hgroupWord : ((groups*bank+1 : ℕ) : ℤ)≤lim.word)
    (hgroupSpace : groups*bank+1≤lim.space)
    (hkeysBefore : keyBase+count≤valueBase) (hvalues : valueBase+groups*bank≤lim.space)
    (hword : ((bank+2^(W+1)+16 : ℕ) : ℤ)≤lim.word)
    (hfactor : (factor : ℤ)≤lim.word)
    (hweightedCount : (factor : ℤ)*(count*U : ℕ)≤lim.word)
    (hhistWord : ((count+1 : ℕ) : ℤ)*U≤lim.word)
    (hcodes : ∀ i<bank, μ (a+i)=(codes i : ℤ))
    (hpairRead : ∀ i<count, μ (pairs+2*i+1)=(dictionaryPosition i : ℤ))
    (hdictionaryPosition : ∀ i<count, dictionaryPosition i<wordCount)
    (hwordRead : ∀ i<count, μ (words+dictionaryPosition i)=(codes (key i) : ℤ))
    (hkey : ∀ i<count, key i<bank)
    (hcodeBound : ∀ i<bank, codes i<2^W)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i<k → k<bank → codes i<codes k)
    (hposRead : ∀ i<count, μ (pairs+2*i)=(originalPosition i : ℤ))
    (hposLt : ∀ i<count, originalPosition i<originalCount)
    (hweightRead : ∀ i<count, μ (weightBase+originalPosition i)=weight i)
    (hweightBound : ∀ i<count, |weight i|≤U)
    (hL : L≤W) (hn : bank<2^L) (hd : d+L+2≤lim.depth) :
    Meets lim P pMain d
      [a,bank,powers,L,pairs,count,words,wordCount,keyBase,valueBase,
        weightBase,originalCount,factor,groupBase,groups] μ (time L count bank groups)
      (fun _ ν => (∀ r<groups*bank, ν (valueBase+r)=
        (factor : ℤ)*LightTernaryWeightedHistogram.total (fun i => group i*bank+key i) weight r count) ∧
        ∀ x, (x<keyBase ∨ keyBase+count≤x) →
          (x<valueBase ∨ valueBase+groups*bank≤x) → ν x=μ x) := by
  have hk := LightTernaryGroupedSourceKeys.meets (d := d+1) hkeys hsearch μ codes
    dictionaryPosition key group hw ha hpair hwords hpows hgroupArray hgroupRead
    hgroupLt hgroupWord hgroupSpace (by omega) hword hcodes
    hpairRead hdictionaryPosition hwordRead hkey hcodeBound hpowers hsorted hL hn (by omega)
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hk _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hk) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> omega)
    on_goal -1 => (rintro res μ₁ ⟨hkeyArray,hkeepKeys⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpos : ∀ i<count, μ₁ (pairs+2*i)=(originalPosition i : ℤ) := by
    intro i hi
    exact (hkeepKeys _ (Or.inl (by omega))).trans (hposRead i hi)
  have hweights : ∀ i<count, μ₁ (weightBase+originalPosition i)=weight i := by
    intro i hi
    exact (hkeepKeys _ (Or.inl (by have hh := hposLt i hi; omega))).trans (hweightRead i hi)
  have hgroupKey : ∀ i<count, group i*bank+key i<groups*bank := by
    intro i hi
    have hg := hgroupLt i hi
    have hk := hkey i hi
    nlinarith
  have hbg : (bank : ℤ)*(groups : ℤ)=((groups*bank : ℕ) : ℤ) := by push_cast; ring
  have hh := LightTernaryWeightedHistogram.meets (d := d+1) hhist hfill μ₁
    (fun i => group i*bank+key i) originalPosition weight hw (by omega) hkeysBefore (by omega) (by omega)
    hvalues hkeyArray hpos hweights hgroupKey hposLt hweightBound hhistWord
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hh) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbg,LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbg,LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hbg,LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> omega)
    on_goal -1 => (rintro res μ₂ ⟨hcounts,hkeepHist⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hbound : ∀ j<groups*bank, |μ₂ (valueBase+j)|≤(count*U : ℕ) := by
    intro j hj
    rw [hcounts j hj]
    simpa only [Nat.cast_mul] using
      LightTernaryWeightedHistogram.total_abs_le (fun i => group i*bank+key i) weight j count U hweightBound
  have hs := LightTernarySourceHistogram.scale_meets (d := d+1) hscale μ₂ factor
    hw hvalues hbound hfactor hweightedCount
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbg,LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [hbg,LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hbg,LightTernaryGroupedSourceKeys.time,LightTernaryWeightedHistogram.time, LightTernarySourceHistogram.scaleTime] <;> omega)
    on_goal -1 => (rintro res ν ⟨hscaled,hkeepScale⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_⟩
  · intro r hr
    change ν (valueBase+r)=(factor : ℤ)*LightTernaryWeightedHistogram.total (fun i => group i*bank+key i) weight r count
    rw [hscaled r hr,hcounts r hr]
  · intro x hx hy
    exact (hkeepScale x hy).trans ((hkeepHist x hy).trans (hkeepKeys x hx))

def program : Program := [body 1 3 5,LightTernaryGroupedSourceKeys.body 2,
  LightBandLookup.searchBody 2,LightTernaryWeightedHistogram.body 4,
  fillBody,LightTernarySourceHistogram.scaleBody]

theorem time_bound (L count bank groups : ℕ) :
    time L count bank groups≤1000*(L+1)*(count+groups*bank+1) := by
  have hk := LightTernaryGroupedSourceKeys.time_bound L count
  have hh := LightTernaryWeightedHistogram.time_bound count (groups*bank)
  unfold time LightTernarySourceHistogram.scaleTime
  nlinarith [Nat.zero_le (L*(groups*bank))]

end ThreeSum.LightTernaryGroupedSources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


