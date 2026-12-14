-- Prove2me | Definitions.hex_7d.hex_4b.Def_WSubmissionWeightedGlobalLightTernaryFastProgramProof
-- name    : WSubmissionWeightedGlobalLightTernaryFastProgramProof
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:59:50.64314+00:00
-- url     : https://prove2.me/theorems/7d4b406c-4a8c-5acb-8389-49d6682cf7b9
-- title:
--   W module Submission.Weighted.Global.LightTernaryFastProgramProof
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_12.hex_69.Def_WSubmissionWeightedGlobalLightTernaryFastProgram
import Definitions.hex_54.hex_75.Def_WSubmissionWeightedGlobalTernaryGlobalPreludeTime
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalFastProgramProof
open Light LightWeightedGlobalFastProgram LightWeightedGlobalGlobalPrelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def scanFree (M b p K κ n free : ℕ) : ℕ :=
  finish free (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
    (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ))

/-- Facts furnished by execution of the genuine once-per-input prelude'. -/
def Receipt (M b p K κ n free c : ℕ) [Fact p.Prime] (μ ν : ℕ→ℤ) : Prop :=
  Irreducible (TernaryExtensionEncoding.monicOfCode (p:=p)
    (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) c) ∧
  Seg ν free (header n (n^κ) (LightWeightedGlobalDimensions.r M n)
    (LightWeightedGlobalDimensions.J M b n (n^κ)) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
    (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) free c) ∧
  Seg ν (params free) (LightScales.values n) ∧
  LightWeightedGlobalGlobalPreludeProof.Menu ν (backend free) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
    (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ)) c ∧
  Kept μ ν free

theorem lift_global {lim : Limits} {M b p K κ entry depth T : ℕ}
    {vals : List ℤ} {μ : ℕ→ℤ} {Post : ℤ→(ℕ→ℤ)→Prop}
    (color : Program) (colorMain : ℕ)
    (h : Meets lim (LightWeightedGlobalGlobalPrelude.program M b p K κ) entry depth vals μ T Post) :
    Meets lim (program M b p K κ color colorMain) entry depth vals μ T Post := by
  have hh := h.append (color.map (ReportingHostRelocation.relocate 50)++
    LightColorParameters.program.map (ReportingHostRelocation.relocate (50+color.length))++
    [LightColorScan.body (scanEntry color) (50+color.length) (50+colorMain),
      LightColorScanHost.body (scanEntry color),LightWeightedGlobalFastProgram.body (hostEntry color)])
  simpa only [LightWeightedGlobalFastProgram.program,parameterLibrary,colorsLibrary,ReportingHostRelocation.program,
    LightWeightedGlobalGlobalPrelude.program_length,colorsLibrary_length,List.length_append,List.length_map,List.append_assoc] using hh

def time (M b p K κ colorTime n : ℕ) : ℕ :=
  WeightedGlobalGlobalPreludeTime.uniformTime M b p K κ n+LightColorScanHost.time colorTime n+1000

/-- Operational composition of the actual global prelude', complete coloring
scan and main entry. The color premise is the child program's contract; the
final unconditional solver must instantiate it with the concrete color proof. -/
theorem meets_of_colors {lim : Limits} {M b p K κ n src free depth colorMain colorTime colorDepth : ℕ}
    [Fact p.Prime] (color : Program) (x : Fin n→ℤ) (μ : ℕ→ℤ)
    (hM : 1<M) (hb : 1<b) (hn : 0<n) (hsrc : src≤free)
    (H : (WeightedGlobalGlobalPreludeResources.need M b p K κ n (n^κ)).Ok lim free (depth+1))
    (hspace : scanFree M b p K κ n free+6≤lim.space)
    (hword : (LightColorScanHost.word n : ℤ)≤lim.word)
    (hd : depth+ColorParameters.count (LightColorParametersCosts.width n)+colorDepth+5≤lim.depth)
    (hcolor : ∀c<p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ)), ∀ν₀,
      Receipt M b p K κ n free c μ ν₀→
      ∀ (i : ℕ) (hi : i < ColorParameters.count (LightColorParametersCosts.width n)) (ν : ℕ→ℤ),
      Kept ν₀ ν (scanFree M b p K κ n free)→
      Seg ν (scanFree M b p K κ n free) (ColorParameters.fields (ColorParameters.parameter hi))→
      ∀dd, dd+colorDepth≤lim.depth→
      Meets lim (program M b p K κ color colorMain) (50+colorMain) dd
        [src,n,params free,scanFree M b p K κ n free,scanFree M b p K κ n free+6] ν colorTime
        (fun z ξ=>(z=0∨z=1) ∧ (z=1↔ColorClassLists.witness (ColorParameters.parameter hi) x) ∧
          Kept ν ξ (scanFree M b p K κ n free))) :
    Meets lim (program M b p K κ color colorMain) (mainEntry color) depth [src,n,free] μ
      (time M b p K κ colorTime n)
      (fun z ν=>(z=0∨z=1) ∧ (z=1↔Coloring.DistinctZeroSum x) ∧ Kept μ ν free) := by
  have hw := H.space
  have hfree : free+33≤scanFree M b p K κ n free := by
    unfold scanFree finish backend
    omega
  have hparams : params free<scanFree M b p K κ n free := by unfold params; omega
  have hsrc' : src≤scanFree M b p K κ n free := by omega
  have hglobal := lift_global color colorMain
    (WeightedGlobalGlobalPreludeTime.need_meets_uniform μ hM hb hn H)
  apply Meets.of_body (main_lookup M b p K κ color colorMain)
  unfold LightWeightedGlobalFastProgram.body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hglobal _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hglobal) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro result ν₀ ⟨c,hc,hresult,hirred,hheader,hscales,hmenu,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have receipt : Receipt M b p K κ n free c μ ν₀ := ⟨hirred,hheader,hscales,hmenu,hkeep⟩
  have h6 : ν₀ (free+6)=(params free : ℤ) := by
    simpa only [header,List.getElem_cons_succ,List.getElem_cons_zero] using hheader 6 (by simp [header])
  have h8 : ν₀ (free+8)=(scanFree M b p K κ n free : ℤ) := by
    simpa only [header,List.getElem_cons_succ,List.getElem_cons_zero,scanFree] using hheader 8 (by simp [header])
  have ha6 : ((free:ℤ)+6).toNat=free+6 := by omega
  have ha8 : ((free:ℤ)+8).toNat=free+8 := by omega
  have hpword : (params free : ℤ)≤lim.word := (Int.ofNat_le.mpr (hparams.le.trans (by omega))).trans hw
  have hfword : (scanFree M b p K κ n free : ℤ)≤lim.word := (Int.ofNat_le.mpr (by omega)).trans hw
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (params free : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult,h6,ha6] <;> first | omega | (ring_nf; omega)) | omega | (simp [hresult,h6,ha6] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hresult,h6,ha6] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (scanFree M b p K κ n free : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult,h8,ha8] <;> first | omega | (ring_nf; omega)) | omega | (simp [hresult,h8,ha8] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hresult,h8,ha8] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hbits : ν₀ (params free)=(Scales.inputBits n : ℤ) := by
    simpa [LightScales.values] using hscales 0 (by simp [LightScales.values])
  have hhost := (host_procs M b p K κ color colorMain).meets (d:=depth+1) x ν₀ hw hspace hsrc'
    hparams hword (by omega) hbits (hcolor c hc ν₀ receipt)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hhost _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hhost) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro z ξ ⟨hbool,hresult,hkeep'⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hbool,hresult,?_⟩
  intro i hi
  exact (hkeep' i (by omega)).trans (hkeep i hi)

end ThreeSum.LightWeightedGlobalFastProgramProof
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


