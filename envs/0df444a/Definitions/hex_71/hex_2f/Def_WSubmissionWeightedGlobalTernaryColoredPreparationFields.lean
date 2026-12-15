-- Prove2me | Definitions.hex_71.hex_2f.Def_WSubmissionWeightedGlobalTernaryColoredPreparationFields
-- name    : WSubmissionWeightedGlobalTernaryColoredPreparationFields
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:38:46.98468+00:00
-- url     : https://prove2.me/theorems/712f3f6a-a988-5ac2-ba35-9c5da0fdf886
-- title:
--   W module Submission.Weighted.Global.TernaryColoredPreparationFields
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_34.hex_3c.Def_WSubmissionWeightedGlobalTernaryColoredLoopSetup
import Definitions.hex_80.hex_b4.Def_WSubmissionWeightedGlobalLightTernaryColoredInitializationProof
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
namespace ThreeSum.WeightedGlobalColoredPreparationFields
open Light WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup LightWeightedGlobalColorPreparation
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
variable {κ : ℕ}

def fields (P : Profile κ) (n free menu : ℕ) (A B C : List ℤ) : List ℕ :=
  let J:=J P n
  let W:=LightColorParametersCosts.width n
  [LightTernaryColorPrelude.av free n,A.length,LightTernaryColorPrelude.bv free n,B.length,
    LightTernaryColorPrelude.cv free n,C.length,bMatrix free n W,cMatrix free n W B.length J,
    oMatrix free n W A.length B.length C.length J,A.length*2^J,
    positions free n W A.length B.length C.length J,carry free n W A.length B.length C.length J,
    work free n W A.length B.length C.length J,
    arenaFree free n W A.length B.length C.length J (n^κ),n^κ,rounds P n,J,q P n,menu]

def field (P : Profile κ) (n free menu : ℕ) (A B C : List ℤ) (i : ℕ) :=
  (fields P n free menu A B C).getD i 0

theorem header_eq (P : Profile κ) (n free menu : ℕ) (A B C : List ℤ) :
    LightWeightedGlobalColorPreparationProof.header free n (n^κ) (rounds P n) (J P n) (q P n) menu A B C=
      (fields P n free menu A B C).map (fun i=>(i:ℤ)) := rfl

theorem reads {P : Profile κ} {n free menu : ℕ} {A B C : List ℤ} {μ : ℕ→ℤ}
    (H : Seg μ (headerAt free n (LightColorParametersCosts.width n))
      (LightWeightedGlobalColorPreparationProof.header free n (n^κ) (rounds P n) (J P n) (q P n) menu A B C)) :
    ∀i<19,μ (headerAt free n (LightColorParametersCosts.width n)+i)=(field P n free menu A B C i:ℤ) := by
  intro i hi
  have hh:=H.getD (by simpa using hi) 0
  rw [header_eq] at hh
  exact hh.trans (List.getD_map (fields P n free menu A B C) 0 (fun j : ℕ=>(j:ℤ)))

theorem header_before (P : Profile κ) (n free : ℕ) (A B C : List ℤ) :
    headerAt free n (LightColorParametersCosts.width n)+19≤(input P n free A B C).free := by
  change _≤arenaFree free n (LightColorParametersCosts.width n) A.length B.length C.length (J P n) (n^κ)
  unfold arenaFree work oMatrix positions carry cMatrix bMatrix
  omega

theorem runtime_values (P : Profile κ) (n free menu : ℕ) (A B C : List ℤ) :
    LightWeightedGlobalColoredInitializationProof.runtimeValues n P.p (4^WeightedGlobalLocalParameters.fixedLength P.m) P.F
      (field P n free menu A B C)=
      LightWeightedGlobalColoredInitializationProof.values n (n^κ) (input P n free A B C).free
        (arrays P n free menu A B C).Bmatrix B.length (arrays P n free menu A B C).Cmatrix C.length
        (arrays P n free menu A B C).Omatrix (A.length*2^(J P n))
        (arrays P n free menu A B C).positions menu (J P n) P.p (4^WeightedGlobalLocalParameters.fixedLength P.m) P.F (q P n) := by
  rfl

end ThreeSum.WeightedGlobalColoredPreparationFields
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


