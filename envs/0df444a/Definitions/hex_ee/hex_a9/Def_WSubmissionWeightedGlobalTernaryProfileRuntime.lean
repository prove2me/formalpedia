-- Prove2me | Definitions.hex_ee.hex_a9.Def_WSubmissionWeightedGlobalTernaryProfileRuntime
-- name    : WSubmissionWeightedGlobalTernaryProfileRuntime
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:46:57.661655+00:00
-- url     : https://prove2.me/theorems/eea946d4-3ddf-5921-b035-019aa29acc3f
-- title:
--   W module Submission.Weighted.Global.TernaryProfileRuntime
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_9e.hex_f1.Def_WSubmissionWeightedGlobalTernaryConcreteProfile
import Definitions.hex_1d.hex_fa.Def_WSubmissionWeightedGlobalTernaryActualGlobalQueryRuntime
import Definitions.hex_2f.hex_62.Def_WSubmissionWeightedGlobalTernaryFastProgramBudget
import Definitions.hex_01.hex_f7.Def_WSubmissionThreeSumTernarySolverEndBridge
import Definitions.hex_5e.hex_b3.Def_WSubmissionThreeSumApspLangToMachine
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalConcreteProfile.Profile
open Light StageBounds WeightedGlobalLocalParameters WeightedGlobalActualColoredRuntime
open WeightedGlobalActualPrefixRuntime WeightedGlobalOversizeOverhead Filter
open scoped Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {κ : ℕ}

def wordD (P : Profile κ) : ℕ :=256*(P.allocation.D+1)

/-- The actual per-color envelope depends only on the fixed magnitude
exponent's profile and original input length. -/
def colorTime (P : Profile κ) : ℕ→ℕ :=
  WeightedGlobalActualGlobalQueryRuntime.uniformTime P.K P.k 19 3 P.m P.F P.wordD
    P.allocation.E κ P.p P.H P.radix

def fastTime (P : Profile κ) (n : ℕ) : ℕ :=
  LightWeightedGlobalFastProgramProof.time P.M P.radix P.p P.K κ (P.colorTime n) n

theorem preparation_le_colorTime (P : Profile κ) (n : ℕ) :
    LightWeightedGlobalColorPreparationProof.time n
      (LightWeightedGlobalDimensions.J P.M P.radix n (n^κ)) (n^κ)+
      LightWeightedGlobalArenaTemplate.time P.allocation.E+LightTernaryInitialBudgets.time P.K+10000≤
        P.colorTime n := by
  unfold colorTime WeightedGlobalActualGlobalQueryRuntime.uniformTime WeightedGlobalActualColoredRuntime.uniformTime
  change _≤LightWeightedGlobalColorPreparationProof.time n
    (LightWeightedGlobalDimensions.J P.M P.radix n (n^κ)) (n^κ)+_+_+_+10000+_
  omega

theorem colorTime_large (P : Profile κ) (n : ℕ) : 10000≤P.colorTime n := by
  have hh := preparation_le_colorTime P n
  omega

theorem color_powerBound (P : Profile κ) : PowerBound P.colorTime exponent := by
  have hδ : 0≤microAllowance P.K := by unfold microAllowance; positivity
  have hroom := (selected_room P.large).le
  exact WeightedGlobalActualGlobalQueryRuntime.PB
    P.blockPositive P.radix_gt_one hδ P.carry hroom

theorem fast_powerBound (P : Profile κ) : PowerBound P.fastTime exponent :=
  WeightedGlobalFastProgramBudget.full P.blockPositive P.radix_gt_one P.color_powerBound
    (by norm_num [exponent])

def hybridProgram (P : Profile κ) : Program :=
  TernaryHybridCore.program P.program P.main κ P.cutoff

def hybridMain (P : Profile κ) : ℕ :=P.program.length+5

def hybridNeed (P : Profile κ) : ℕ→ℕ→Need :=
  TernaryHybridResources.need P.need κ P.cutoff

def hybridTime (P : Profile κ) : ℕ→ℕ→ℕ :=
  TernaryHybridCore.time P.fastTime κ P.cutoff

theorem hybrid_polyNeed (P : Profile κ) : PolyNeed P.hybridNeed :=
  TernaryHybridResources.poly_need P.need P.polyNeed κ P.cutoff

theorem hybrid_time_target (P : Profile κ) :
    ∀ᶠ n : ℕ in atTop,
      timeUpTo P.hybridTime n ((n:ℝ)^(κ:ℝ))≤(n:ℝ)^(19202794081847423/10000000000000000:ℝ) :=
  TernaryHybridCosts.timeUpTo_eventually P.fast_powerBound
    (by norm_num [exponent]) (by norm_num [exponent]) κ P.cutoff

end ThreeSum.WeightedGlobalConcreteProfile.Profile
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


