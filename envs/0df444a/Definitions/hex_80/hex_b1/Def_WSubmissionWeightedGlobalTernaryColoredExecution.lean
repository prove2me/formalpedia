-- Prove2me | Definitions.hex_80.hex_b1.Def_WSubmissionWeightedGlobalTernaryColoredExecution
-- name    : WSubmissionWeightedGlobalTernaryColoredExecution
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:52:57.274361+00:00
-- url     : https://prove2.me/theorems/80b1fe0d-900e-518f-9e5d-642653393c16
-- title:
--   W module Submission.Weighted.Global.TernaryColoredExecution
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_53.hex_86.Def_WSubmissionWeightedGlobalTernaryColoredNonemptyExecution
import Definitions.hex_66.hex_99.Def_WSubmissionWeightedGlobalTernaryProfilePreparation
import Definitions.hex_3a.hex_6a.Def_WSubmissionWeightedGlobalTernaryColoredExecutionTime
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredExecution
open Light WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup LightWeightedGlobalFastProgramProof
open WeightedGlobalLocalParameters LightWeightedGlobalColoredSolver
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {κ : ℕ}

/-- The literal per-color driver, including empty-class short circuit,
computed field initialization, every selected prefix, and final detection. -/
theorem meets {lim : Limits} {n free src c depth i : ℕ}
    (P : Profile κ) (x : Fin n→ℤ) (μ ν₀ ν : ℕ→ℤ)
    (hi : i<ColorParameters.count (LightColorParametersCosts.width n))
    (hcutoff : P.cutoff≤n) (hsrc : src+n≤free)
    (Hglobal : Receipt P.M P.radix P.p P.K κ n free c μ ν₀)
    (hkeep : Kept ν₀ ν (scanFree P.M P.radix P.p P.K κ n free))
    (hfields : Seg ν (scanFree P.M P.radix P.p P.K κ n free)
      (ColorParameters.fields (ColorParameters.parameter hi)))
    (hneed : (P.colorNeed n (n^κ)).Ok lim
      (scanFree P.M P.radix P.p P.K κ n free+6) depth)
    (hinput : Seg μ src (List.ofFn x)) (hbound : ∀i,|x i|≤((n^κ:ℕ):ℤ)) :
    Meets lim P.color (WeightedGlobalExecutable.colorMain (p:=P.p) P.K) depth
      [src,n,LightWeightedGlobalGlobalPrelude.params free,scanFree P.M P.radix P.p P.K κ n free,
        scanFree P.M P.radix P.p P.K κ n free+6] ν (P.colorTime n)
      (fun z ξ=>(z=0∨z=1) ∧ (z=1↔ColorClassLists.witness (ColorParameters.parameter hi) x) ∧
        Kept ν ξ (scanFree P.M P.radix P.p P.K κ n free)) := by
  classical
  let cf:=scanFree P.M P.radix P.p P.K κ n free+6
  let menu:=WeightedGlobalProfilePreparation.menu P n free
  letI : Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c)) :=⟨Hglobal.1⟩
  have hinputs:=P.inputGuards n hcutoff
  have hn : 0<n := by have:=hinputs.1;omega
  have HH:=WeightedGlobalGlobalReceiptTransport.receipt_keep Hglobal hkeep
  have hp:=WeightedGlobalProfilePreparation.meets P x μ ν₀ ν hi hn hsrc Hglobal hkeep hfields hneed hinput hbound
  have hprepTime:=WeightedGlobalColoredExecutionTime.preparation P n cf menu c ν hcutoff
  dsimp only [J] at hprepTime
  have hw0 : (0:ℤ)≤lim.word := (Int.natCast_nonneg _).trans hneed.word
  have hd0 : depth+1<lim.depth := by
    have hh:=(WeightedGlobalColoredSolverNeed.preparation_bounds P.allocation hneed).kernelDepth
    omega
  apply Meets.of_body (WeightedGlobalColoredProgramIdentity.main_lookup P)
  rw [LightWeightedGlobalColoredInitializationProof.body_eq]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hp) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro ret prep hout <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.iteIffThen (ret=0) (fun hz => ?_) (fun hnz => ?_) ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    all_goals (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_))
  · subst ret
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (0:ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨Or.inl rfl,?_,?_⟩
    · have hh:=hout.zero_no_witness
      simp [hh]
    · intro a ha
      exact hout.1 a (by dsimp only [cf];omega)
  · have hr : ret=(LightWeightedGlobalColorPreparation.headerAt cf n (LightColorParametersCosts.width n):ℤ) := by
      rcases hout with ⟨_,A,B,C,_,_,_,hcase⟩
      rcases hcase with ⟨he,_⟩|⟨he,_⟩
      · exact (hnz he).elim
      · exact he
    have hbkd : LightWeightedGlobalGlobalPrelude.backend free+
        LightExtensionBackendLayout.reserve (dim P n) P.p (q P n) (J P n)≤cf := by
      change scanFree P.M P.radix P.p P.K κ n free≤cf
      dsimp only [cf]
      omega
    obtain ⟨A,B,C,hmeta,hA,hB,hC,NA,NB,NC,header,original⟩:=
      WeightedGlobalPreparedOriginals.of_output (C0:=cells P n) (weightCap:=weight P n) (queryTime:=0)
        (c:=c) (dim_pos P n) ν prep (ColorParameters.parameter hi) x ret hout hnz hbound P.radix_gt_one
        (by have hh : 2*P.radix<P.p:=P.basePrime;omega) hbkd HH.2.2.2.1
    have horiginal:=originals_query_time original (queryTime P n cf A B C)
    have hNE:=WeightedGlobalColoredNonemptyExecution.ends P n cf menu c A B C
      (ColorClassLists.classList (ColorParameters.parameter hi) x 0 1)
      (ColorClassLists.classList (ColorParameters.parameter hi) x 1 1)
      (ColorClassLists.classList (ColorParameters.parameter hi) x 2 (-1)) prep
      (setLocal [src,n,LightWeightedGlobalGlobalPrelude.params free,scanFree P.M P.radix P.p P.K κ n free,cf] 5 ret)
      hcutoff hneed hmeta NA NB NC header horiginal (by simp [frame_setLocal])
      (by simpa [frame_setLocal] using hr)
    have hT:=WeightedGlobalColoredRuntimeCertificate.body_time_le P n cf menu c A B C prep hmeta hinputs
    dsimp only [J] at hT
    have hwitness:=WeightedGlobalColoredPreparationCall.normalized_indexed_witness NA NB NC
    have hcf : cf≤(input P n cf A B C).free := by
      change cf≤LightWeightedGlobalColorPreparation.arenaFree cf n (LightColorParametersCosts.width n)
        A.length B.length C.length (J P n) (n^κ)
      unfold LightWeightedGlobalColorPreparation.arenaFree LightWeightedGlobalColorPreparation.work
        LightWeightedGlobalColorPreparation.oMatrix LightWeightedGlobalColorPreparation.positions
        LightWeightedGlobalColorPreparation.carry LightWeightedGlobalColorPreparation.cMatrix
        LightWeightedGlobalColorPreparation.bMatrix LightWeightedGlobalColorPreparation.headerAt
      omega
    change Ends lim P.color depth
      (LightWeightedGlobalColoredInitializationProof.initChunk P.p (4^fixedLength P.m) P.F
        (WeightedGlobalColoredNonemptyExecution.tail P) ;; .skip) _ _ _
    apply Ends.pieceThen hNE (hT:=by
      dsimp only [WeightedGlobalColoredNonemptyExecution.postTime]
      simp only [v,k,Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega)
    · intro σ hs
      apply Ends.skip
      refine ⟨?_,?_,?_⟩
      · rw [hs.1]
        split_ifs <;> simp
      · rw [hs.1,←hwitness]
        by_cases ht : ∃i<A.length,∃j<B.length,∃k<C.length, C.getD k 0=A.getD i 0+B.getD j 0
        · simp only [if_pos ht];exact iff_of_true trivial ht
        · simp only [if_neg ht];exact iff_of_false (by norm_num) ht
      · intro a ha
        rw [hs.2 a (by dsimp only [cf] at *;omega)]
        exact hout.1 a (by dsimp only [cf];omega)

end ThreeSum.WeightedGlobalColoredExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


