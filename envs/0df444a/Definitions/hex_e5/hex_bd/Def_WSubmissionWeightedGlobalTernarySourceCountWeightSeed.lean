-- Prove2me | Definitions.hex_e5.hex_bd.Def_WSubmissionWeightedGlobalTernarySourceCountWeightSeed
-- name    : WSubmissionWeightedGlobalTernarySourceCountWeightSeed
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:45:23.650742+00:00
-- url     : https://prove2.me/theorems/e5bdb4dd-4b2a-53f0-97cc-a6d6e5181393
-- title:
--   W module Submission.Weighted.Global.TernarySourceCountWeightSeed
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_c4.hex_15.Def_WSubmissionWeightedSourceCountExecutionFactory
import Definitions.hex_00.hex_4a.Def_WSubmissionThreeSumTernarySourceWeightSeed
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Readiness before signed source weights are written by the actual channel
initializers. Completing it uses only their proved output-array contents. -/
noncomputable section
namespace ThreeSum.WeightedSourceCountExecutionFactory
open Light TernaryJointType

structure Seed {N : ℕ} (S : Setup N) (lim : Limits) (d boundary : ℕ) (μ : ℕ→ℤ)
    (leftWeight rightWeight : ℕ→ℤ) : Prop where
  layout : Layout S
  left : TernarySourceExecutionFactory.Seed S.left lim (d+1) μ leftWeight S.front.E.word
  right : TernarySourceExecutionFactory.Seed S.right lim (d+1) μ rightWeight S.front.E.word
  front : WeightedCountExecutionFactory.Ready S.front lim (d+1) μ (S.F leftWeight) (S.G rightWeight)
  leftInputBefore : S.left.src+S.left.NL≤boundary
  leftCodesBefore : S.left.a+S.left.bank≤boundary
  leftPowersBefore : S.left.powers+(S.left.W+1)≤boundary
  rightInputBefore : S.right.src+S.right.NL≤boundary
  rightCodesBefore : S.right.a+S.right.bank≤boundary
  rightPowersBefore : S.right.powers+(S.right.W+1)≤boundary
  frontCodesBefore : S.front.f.bank+S.front.f.nb≤boundary
  frontRecordsBefore : S.front.records+3*S.front.count≤boundary
  boundaryBefore : boundary≤S.left.base0
  depth : d<lim.depth

structure Immutable {N : ℕ} (S : Setup N) (keep : ℕ) : Prop where
  leftInput : S.left.src+S.left.NL≤keep
  leftCodes : S.left.a+S.left.bank≤keep
  leftPowers : S.left.powers+(S.left.W+1)≤keep
  rightInput : S.right.src+S.right.NL≤keep
  rightCodes : S.right.a+S.right.bank≤keep
  rightPowers : S.right.powers+(S.right.W+1)≤keep
  frontCodes : S.front.f.bank+S.front.f.nb≤keep
  frontRecords : S.front.records+3*S.front.count≤keep

theorem Seed.transport {N : ℕ} {S : Setup N} {lim : Limits} {d boundary keep : ℕ}
    {μ ν : ℕ→ℤ} {leftWeight rightWeight : ℕ→ℤ}
    (H : Seed S lim d boundary μ leftWeight rightWeight) (hkeep : Kept μ ν keep)
    (I : Immutable S keep) : Seed S lim d boundary ν leftWeight rightWeight := by
  exact {H with
    left := H.left.transport hkeep I.leftInput I.leftCodes I.leftPowers
    right := H.right.transport hkeep I.rightInput I.rightCodes I.rightPowers
    front := H.front.transport hkeep I.frontCodes I.frontRecords}

theorem Seed.finish {N : ℕ} {S : Setup N} {lim : Limits} {d boundary : ℕ}
    {μ ν : ℕ→ℤ} {leftWeight rightWeight : ℕ→ℤ}
    (H : Seed S lim d boundary μ leftWeight rightWeight) (hkeep : Kept μ ν boundary)
    (hleftRead : ∀ i<S.left.NL, ν (S.left.weightBase+i)=leftWeight i)
    (hrightRead : ∀ i<S.right.NL, ν (S.right.weightBase+i)=rightWeight i) :
    Ready S lim d ν leftWeight rightWeight where
  layout := H.layout
  left := (H.left.transport hkeep H.leftInputBefore H.leftCodesBefore H.leftPowersBefore).finish hleftRead
  right := (H.right.transport hkeep H.rightInputBefore H.rightCodesBefore H.rightPowersBefore).finish hrightRead
  front := H.front.transport hkeep H.frontCodesBefore H.frontRecordsBefore
  depth := H.depth

theorem Seed.run_physical {N a b : ℕ} {S : Setup N} {lim : Limits} {d boundary : ℕ}
    {μ ν : ℕ→ℤ} {leftWeight rightWeight : ℕ→ℤ}
    (H : Seed S lim d boundary μ leftWeight rightWeight) (hkeep : Kept μ ν boundary)
    (hleftRead : ∀ i<S.left.NL, ν (S.left.weightBase+i)=leftWeight i)
    (hrightRead : ∀ i<S.right.NL, ν (S.right.weightBase+i)=rightWeight i)
    (hleft : ∀ pair∈S.left.records, WeightedGlobalBank.rank (S.front.E.word (S.left.key pair.2))=a)
    (hright : ∀ pair∈S.right.records, WeightedGlobalBank.rank (S.front.E.word (S.right.key pair.2))=b)
    (hQ : ∀ j<S.front.count, WeightedGlobalBank.rank (S.front.Q j)=a+b) :
    Meets lim S.program 134 d S.argv ν S.runtime
      (fun _ ξ => Kept ν ξ boundary ∧ ∀ j<S.front.count,
        ξ (S.front.dst+j)=TernaryConvolution.factorial (S.front.Q j)*
          TernaryWeightedPhysicalSources.pairWeight
            (TernarySourceHostModel.channel S.left.records S.left.group (S.front.group j))
            (TernarySourceHostModel.channel S.right.records S.right.group (S.front.group j))
            (fun pair => S.front.E.word (S.left.key pair.2))
            (fun pair => S.front.E.word (S.right.key pair.2))
            (fun pair => leftWeight pair.1) (fun pair => rightWeight pair.1) (S.front.Q j)) := by
  apply ((H.finish hkeep hleftRead hrightRead).run_physical hleft hright hQ).mono le_rfl
  rintro r ξ ⟨hprefix,hvalue⟩
  exact ⟨fun x hx => hprefix x (lt_of_lt_of_le hx H.boundaryBefore),hvalue⟩

end ThreeSum.WeightedSourceCountExecutionFactory
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


