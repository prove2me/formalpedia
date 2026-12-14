-- Prove2me | Definitions.hex_26.hex_4b.Def_WSubmissionThreeSumLightColorScanHost
-- name    : WSubmissionThreeSumLightColorScanHost
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:17:13.165524+00:00
-- url     : https://prove2.me/theorems/264b55ff-45e4-52d6-a4d2-d3ed538902d6
-- title:
--   W module Submission.ThreeSum.LightColorScanHost
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_af.hex_92.Def_WSubmissionThreeSumLightColorScan
import Definitions.hex_c6.hex_4c.Def_WSubmissionThreeSumLightParameterInit
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Load the actual index width and run the entire coloring family -/

namespace ThreeSum.LightColorScanHost

open Light ColorParameters LightColorParametersCosts

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def body (pScan : ℕ) : Stmt :=
  .set 4 (M (v 2) +' k 1) ;;
  .set 5 (k 81 *' v 4 *' v 4) ;;
  .call pScan [v 0,v 1,v 2,v 3,v 4,v 5] 0

def time (colorTime n : ℕ) : ℕ :=
  LightColorScan.time colorTime (width n) (count (width n))+100

def word (n : ℕ) : ℕ := n+count (width n)+width n+100

theorem parameters_bits {n params : ℕ} {μ : ℕ → ℤ}
    (H : Seg μ params (LightParameterInit.values n)) : μ params=(Scales.inputBits n : ℤ) := by
  have hh := H 0 (by simp [LightParameterInit.values,LightScales.values])
  simpa [LightParameterInit.values,LightScales.values] using hh

structure Procs (P : Program) (pMain : ℕ) where
  pScan : ℕ
  scan : LightColorScan.Procs P pScan
  main : P[pMain]?=some (body pScan)

variable {lim : Limits} {P : Program}

theorem Procs.meets {pMain src n params free colorTime colorDepth d : ℕ}
    (R : Procs P pMain) (x : Fin n → ℤ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : free+6 ≤ lim.space) (hsrc : src ≤ free) (hparams : params < free)
    (hword : (word n : ℤ) ≤ lim.word)
    (hd : d+count (width n)+colorDepth+4 ≤ lim.depth)
    (hread : μ params=(Scales.inputBits n : ℤ))
    (hcolor : ∀ (i : ℕ) (hi : i < count (width n)) (ν : ℕ → ℤ),
      Kept μ ν free → Seg ν free (fields (parameter hi)) →
      ∀ dd : ℕ, dd+colorDepth ≤ lim.depth →
      Meets lim P R.scan.pColor dd [src,n,params,free,free+6] ν colorTime
        (fun r ξ => (r=0 ∨ r=1) ∧
          (r=1 ↔ ColorClassLists.witness (parameter hi) x) ∧ Kept ν ξ free)) :
    Meets lim P pMain d [src,n,params,free] μ (time colorTime n)
      (fun r ξ => (r=0 ∨ r=1) ∧
        (r=1 ↔ Coloring.DistinctZeroSum x) ∧ Kept μ ξ free) := by
  have hWpos : 0 < width n := by unfold width; omega
  have hprod : 81*width n ≤ count (width n) := by
    unfold count
    have hh := Nat.le_mul_of_pos_right (width n) hWpos
    nlinarith
  have hcount : (count (width n) : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have hprodWord : (81 : ℤ)*(width n : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast hprod : (81 : ℤ)*(width n : ℤ) ≤ (count (width n) : ℤ)).trans hcount
  have hfull : (81 : ℤ)*(width n : ℤ)*(width n : ℤ)=(count (width n) : ℤ) := by
    simp only [count,pow_two,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hbits : (Scales.inputBits n : ℤ)+1=(width n : ℤ) := by simp [width]
  apply Meets.of_body R.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (width n : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread,hbits,word,LightColorScan.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hread,hbits,word,LightColorScan.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hread,hbits,word,LightColorScan.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (count (width n) : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfull,hprodWord,word,LightColorScan.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hfull,hprodWord,word,LightColorScan.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hfull,hprodWord,word,LightColorScan.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hs := R.scan.meets x μ hw hspace hsrc hparams.le hword hcolor
    (d := d+1) (t := count (width n)) (ν := μ) le_rfl (by omega) SameOn.refl
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorScan.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightColorScan.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightColorScan.time] <;> omega)
    on_goal -1 => (rintro result ξ ⟨hbool,hresult,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hbool,hresult.trans (ColorScan.hit_complete x (width_sufficient n)),hkeep⟩

end ThreeSum.LightColorScanHost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


